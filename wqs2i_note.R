# =============================================================================
# wqs2i_note.R
# Replication script for the note on two-index weighted quantile sum regression
#
# Notation (follows Kamenetsky et al. 2025, "K2025")
#   beta        coefficients on the quantile scores, J exposures
#   psi+, psi-  positive / negative partial effects, K2025 eq. (2)
#   pi+, pi-    positive / negative INDEX effects, the two WQS2i coefficients
#   v           free parameters behind the weights, w_j = v_j^2 / sum(v^2)
#   "public code" in the tables is the two-index call in K2025's repository
#
# Outputs, relative to OUT:
#   tables/tab1.tex .. tab4.tex, tabS1.tex .. tabS5.tex
#   figures/fig1.pdf, fig2.pdf
#   results.rds     every number behind the tables
#
# Needs: a C compiler (Rtools on Windows, Xcode tools on macOS) and gWQS 3.0.5
#   install.packages("gWQS")
# Run:   Rscript wqs2i_note.R            full run, about 25 minutes on two cores
#        Rscript wqs2i_note.R quick      a few minutes, for checking
#        Rscript wqs2i_note.R full path/to/studypop.csv
# =============================================================================

args  <- commandArgs(trailingOnly = TRUE)
QUICK <- length(args) >= 1 && args[1] == "quick"
NH    <- if (length(args) >= 2) args[2] else
  "https://raw.githubusercontent.com/lizzyagibson/SHARP.Mixtures.Workshop/master/Data/studypop.csv"
OUT   <- if (exists("OUT")) OUT else "."
M     <- if (QUICK) 50 else 1000     # datasets per cell, single-fit estimators and coverage
M_ENS <- if (QUICK) 10 else 200      # datasets per cell, 100-bootstrap ensembles
B_CV  <- if (QUICK) 1000 else 4000   # draws behind each critical value
SEED  <- 20261224
CORES <- if (.Platform$OS.type == "windows") 1L else max(1L, parallel::detectCores())
HAS_GWQS <- suppressPackageStartupMessages(require("gWQS", quietly = TRUE))  # must be attached, not just loaded
for (d in c("tables", "figures")) dir.create(file.path(OUT, d), showWarnings = FALSE, recursive = TRUE)
RES <- list()

# -----------------------------------------------------------------------------
# 0. Compiled helpers
#    fit_wqs : the gWQS objective for a Gaussian outcome, minimized by vmmin,
#              the same BFGS routine that optim() calls inside gWQS
#    subset_* : quantities over all 2^J - 1 non-empty subsets of exposures
# -----------------------------------------------------------------------------
c_src <- '
#include <R.h>
#include <Rinternals.h>
#include <R_ext/Applic.h>
#include <math.h>
typedef struct {int J, two, eff, pos; double n, yy, sy, lam; double *sQ, *Qy, *QQ, *t;} S;
static double rss(S *s, double a){
  int J = s->J; double *t = s->t, p = 0, q = 0, r = 0;
  for (int i = 0; i < J; i++){ double u = 0; p += t[i]*s->Qy[i]; q += t[i]*s->sQ[i];
    for (int j = 0; j < J; j++) u += s->QQ[i + J*j]*t[j]; r += t[i]*u; }
  return s->yy - 2*(a*s->sy + p) + s->n*a*a + 2*a*q + r; }
static double obj(int n, double *p, void *ex){
  S *s = (S*) ex; int J = s->J; double pen = 0, a = 0, b = 0;
  if (s->two){ double bp = fabs(p[1]), bn = fabs(p[2]), *v = p + 3, *u = p + 3 + J;
    for (int i = 0; i < J; i++){ a += v[i]*v[i]; b += u[i]*u[i]; pen += fabs(v[i]) + fabs(u[i]); }
    for (int i = 0; i < J; i++) s->t[i] = bp*v[i]*v[i]/a - bn*u[i]*u[i]/b;
    if (s->eff) pen = bp + bn;                      /* effect penalty: penalize the index effects */
  } else { double c = fabs(p[1]), *v = p + 2; if (!s->pos) c = -c;
    for (int i = 0; i < J; i++){ a += v[i]*v[i]; pen += fabs(v[i]); }
    for (int i = 0; i < J; i++) s->t[i] = c*v[i]*v[i]/a; }
  return rss(s, p[0]) + s->lam*pen; }
static void grad(int n, double *p, double *d, void *ex){
  for (int i = 0; i < n; i++){ double x = p[i]; p[i] = x + 1e-3; double a = obj(n, p, ex);
    p[i] = x - 1e-3; double b = obj(n, p, ex); d[i] = (a - b)/2e-3; p[i] = x; } }
SEXP fit_wqs(SEXP par, SEXP ss, SEXP lam, SEXP two, SEXP eff, SEXP pos){
  S s; SEXP sQ = VECTOR_ELT(ss, 3); s.J = length(sQ);
  s.n = asReal(VECTOR_ELT(ss, 0)); s.yy = asReal(VECTOR_ELT(ss, 1)); s.sy = asReal(VECTOR_ELT(ss, 2));
  s.sQ = REAL(sQ); s.Qy = REAL(VECTOR_ELT(ss, 4)); s.QQ = REAL(VECTOR_ELT(ss, 5));
  s.lam = asReal(lam); s.two = asInteger(two); s.eff = asInteger(eff); s.pos = asInteger(pos);
  s.t = (double*) R_alloc(s.J, sizeof(double));
  int n = length(par); SEXP o = PROTECT(allocVector(REALSXP, n + 2)); double *b = REAL(o);
  int *m = (int*) R_alloc(n, sizeof(int)); for (int i = 0; i < n; i++){ b[i] = REAL(par)[i]; m[i] = 1; }
  int fc = 0, gc = 0, fail = 0; double F = 0;
  vmmin(n, b, &F, obj, grad, 2000, 0, m, R_NegInf, 1e-9, 10, &s, &fc, &gc, &fail);
  b[n] = F; b[n + 1] = fail; UNPROTECT(1); return o; }
/* Gray-code walk: visit every non-empty subset, changing one exposure at a time */
static int low(unsigned long k){ int j = 0; while (!(k & 1UL)){ k >>= 1; j++; } return j; }
static double *subset_sd(double *V, int J){
  unsigned long K = 1UL << J; double *sd = (double*) R_alloc(K, sizeof(double));
  double *Vs = (double*) R_alloc(J, sizeof(double)); int *in = (int*) R_alloc(J, sizeof(int)); double v = 0;
  for (int j = 0; j < J; j++){ Vs[j] = 0; in[j] = 0; }
  for (unsigned long k = 1; k < K; k++){ int j = low(k); double e = in[j] ? -1.0 : 1.0;
    v += 2*e*Vs[j] + V[j + J*j]; for (int i = 0; i < J; i++) Vs[i] += e*V[i + J*j]; in[j] = !in[j];
    sd[k] = sqrt(v > 0 ? v : 0); }
  return sd; }
/* max over subsets of (sum of Z in S)/sd_S, one value per column of Z */
SEXP subset_max(SEXP Z, SEXP V_){
  int J = nrows(Z), B = ncols(Z); double *V = REAL(V_), *sd = subset_sd(V, J), *z = REAL(Z);
  unsigned long K = 1UL << J; int *in = (int*) R_alloc(J, sizeof(int));
  SEXP o = PROTECT(allocVector(REALSXP, B));
  for (int b = 0; b < B; b++){ double s = 0, best = R_NegInf; for (int j = 0; j < J; j++) in[j] = 0;
    for (unsigned long k = 1; k < K; k++){ int j = low(k); s += in[j] ? -z[j + J*b] : z[j + J*b]; in[j] = !in[j];
      double r = s/sd[k]; if (r > best) best = r; }
    REAL(o)[b] = best; if (b % 256 == 0) R_CheckUserInterrupt(); }
  UNPROTECT(1); return o; }
/* max over subsets of sum(b in S) + mult*sd_S, for each multiplier */
SEXP subset_bound(SEXP b_, SEXP V_, SEXP mult){
  int J = length(b_), m = length(mult); double *sd = subset_sd(REAL(V_), J), *b = REAL(b_), s = 0;
  unsigned long K = 1UL << J; int *in = (int*) R_alloc(J, sizeof(int)); for (int j = 0; j < J; j++) in[j] = 0;
  SEXP o = PROTECT(allocVector(REALSXP, m)); for (int i = 0; i < m; i++) REAL(o)[i] = 0;   /* empty set */
  for (unsigned long k = 1; k < K; k++){ int j = low(k); s += in[j] ? -b[j] : b[j]; in[j] = !in[j];
    for (int i = 0; i < m; i++){ double r = s + REAL(mult)[i]*sd[k]; if (r > REAL(o)[i]) REAL(o)[i] = r; } }
  UNPROTECT(1); return o; }
'
local({
  d <- tempfile("wqs2i"); dir.create(d); f <- file.path(d, "wqs2i.c"); writeLines(c_src, f)
  owd <- setwd(d); on.exit(setwd(owd))
  log <- suppressWarnings(system2(file.path(R.home("bin"), "R"), c("CMD", "SHLIB", "wqs2i.c"), stdout = TRUE, stderr = TRUE))
  so <- file.path(d, paste0("wqs2i", .Platform$dynlib.ext))
  if (!file.exists(so)) stop("compilation failed:\n", paste(utils::tail(log, 20), collapse = "\n"))
  dyn.load(so)
})

# -----------------------------------------------------------------------------
# 1. The proposal: identified partial effects with confidence intervals
#    beta, V : coefficients on the quantile scores and their covariance matrix,
#              from any regression (lm, glm, cluster-robust, survey-weighted)
#    psi+ = max over subsets S of sum(beta_j, j in S), so
#      upper limit: pointwise critical value, because the maximizing S is fixed
#      lower limit: simultaneous critical value over all subsets
# -----------------------------------------------------------------------------
partial_effects <- function(beta, V, level = 0.95, B = B_CV, seed = NULL) {
  J <- length(beta); if (J > 22) stop("enumeration over 2^J subsets is meant for J <= 22")
  if (!is.null(seed)) set.seed(seed)
  a  <- 1 - level
  mx <- .Call("subset_max", t(chol(V)) %*% matrix(rnorm(J * B), J), V)
  cl <- unname(quantile(mx, 1 - a / 2)); zu <- qnorm(1 - a / 2)
  pos <- .Call("subset_bound", as.numeric(beta),  V, c(0, -cl, zu))
  neg <- .Call("subset_bound", as.numeric(-beta), V, c(0, -cl, zu))
  one <- rep(1, J); net <- sum(beta); sn <- sqrt(drop(one %*% V %*% one))
  out <- rbind(positive = pos, negative = -neg[c(1, 3, 2)], net = c(net, net - zu * sn, net + zu * sn))
  colnames(out) <- c("estimate", "lower", "upper"); attr(out, "crit") <- cl; out
}
# usage: f <- glm(y ~ ., data = scores_and_covariates); k <- names_of_score_columns
#        partial_effects(coef(f)[k], vcov(f)[k, k])

# -----------------------------------------------------------------------------
# 2. Two-index WQS: compiled replica of the gWQS 3.0.5 pipeline, Gaussian case
#    lam, effect   : penalty, and whether it sits on the two effects
#    b, validation : bootstraps and held-out share (K2025 code: b = 1, 0.6)
#    wp, wn        : starting weights, as in gwqs(wp = , wn = )
# -----------------------------------------------------------------------------
suff <- function(Q, y) list(as.numeric(length(y)), sum(y^2), sum(y), as.numeric(colSums(Q)),
                            as.numeric(crossprod(Q, y)), crossprod(Q) + 0)
bfgs <- function(par, s, lam = 0, two = TRUE, effect = FALSE, pos = TRUE) {
  r <- .Call("fit_wqs", as.numeric(par), s, as.numeric(lam), as.integer(two), as.integer(effect), as.integer(pos))
  k <- length(par); list(par = r[1:k], value = r[k + 1], conv = r[k + 2])
}
wts <- function(v) v^2 / sum(v^2)
start_weights <- function(Q, y, s, lam, pos) {          # auxiliary one-index fits
  J <- ncol(Q); o <- bfgs(c(mean(y), if (pos) 1e-4 else -1e-4, rep(1 / sqrt(J), J)), s, lam, two = FALSE, pos = pos)
  w <- wts(o$par[-(1:2)]); b <- cov(Q %*% w, y)[1]
  if (!(is.finite(b) && (b > 0) == pos && o$conv == 0)) w <- (1 / w) / sum(1 / w)
  if (any(!is.finite(w))) rep(1 / J, J) else w
}
wqs2i <- function(Q, y, lam = 0, effect = FALSE, b = 1, validation = 0.6, wp = NULL, wn = NULL, detail = FALSE) {
  n <- length(y); J <- ncol(Q)
  if (is.null(wp)) { s <- suff(Q, y); wp <- start_weights(Q, y, s, lam, TRUE); wn <- start_weights(Q, y, s, lam, FALSE) }
  hold <- if (validation == 0) rep(FALSE, n) else sample(c(FALSE, TRUE), n, TRUE, c(1 - validation, validation))
  Qt <- Q[!hold, , drop = FALSE]; yt <- y[!hold]; st <- c(mean(y), 1e-4, -1e-4, sqrt(wp), sqrt(wn))
  P <- N <- matrix(NA_real_, b, J); tol <- numeric(b); kp <- kn <- logical(b)
  for (i in seq_len(b)) {
    id <- if (b == 1) seq_along(yt) else sample(length(yt), replace = TRUE); q <- Qt[id, , drop = FALSE]
    o  <- bfgs(st, suff(q, yt[id]), lam, TRUE, effect)
    P[i, ] <- wts(o$par[3 + 1:J]); N[i, ] <- wts(o$par[3 + J + 1:J])
    X  <- cbind(1, q %*% P[i, ], q %*% N[i, ]); g <- lm.fit(X, yt[id])$coefficients
    tol[i] <- 1 - suppressWarnings(cor(X[, 2], X[, 3]))^2
    kp[i] <- isTRUE(g[2] > 0) && o$conv == 0; kn[i] <- isTRUE(g[3] < 0) && o$conv == 0
  }
  if (!any(kp) || !any(kn)) return(if (detail) c(rss = NA, pos = NA, neg = NA, net = NA, overlap = NA) else c(NA_real_, NA_real_))
  avg <- function(W, k) colSums(W[k, , drop = FALSE] * tol[k]^2) / sum(tol[k]^2)
  mp <- avg(P, kp); mn <- avg(N, kn)
  if (validation > 0) { Q <- Q[hold, , drop = FALSE]; y <- y[hold] }
  f <- lm.fit(cbind(1, Q %*% mp, Q %*% mn), y); r <- unname(f$coefficients[2:3])
  if (detail) c(rss = sum(f$residuals^2), pos = r[1], neg = r[2], net = sum(r), overlap = sum(pmin(mp, mn))) else r
}

# Effect-penalized two-index WQS: a one-line change to the CRAN function (Gaussian and binomial)
gwqs_effect <- if (HAS_GWQS) local({
  src <- deparse(gWQS::gwqs, width.cutoff = 500L)
  i <- grep("pen <- sum(abs(wp)) + sum(abs(wn))", src, fixed = TRUE); stopifnot(length(i) == 1)
  src[i] <- 'pen <- abs(initp["pwqs"]) + abs(initp["nwqs"])'
  eval(parse(text = src), asNamespace("gWQS"))
})
# gwqs() re-evaluates its own call to build default starting weights, so every
# argument must reach it as a value. do.call() does that, `...` would not.
run_gwqs <- function(fun, d, mix, covars = NULL, ...) {
  a <- c(list(reformulate(c("pwqs", "nwqs", covars), "y"), mix_name = mix, data = d, q = NULL, family = "gaussian"), list(...))
  g <- suppressWarnings(suppressMessages(do.call(fun, a)))
  w <- g$final_weights[match(mix, g$final_weights$mix_name), ]; b <- unname(coef(g$fit)[c("pwqs", "nwqs")])
  c(rss = sum(resid(g$fit)^2), pos = b[1], neg = b[2], net = sum(b), overlap = sum(pmin(w$mean_weight_p, w$mean_weight_n)))
}

# -----------------------------------------------------------------------------
# 3. Data generator: K2025 eq. (4). Exposure k copies exposure 1 with
#    probability rho[k], which gives that correlation between the scores.
# -----------------------------------------------------------------------------
gen <- function(n, beta, rho = 0, family = "gaussian") {
  J <- length(beta); rho <- c(1, rho, rep(0, J))[1:J]; base <- sample(rep(0:3, length.out = n))
  Q <- sapply(seq_len(J), function(k) { x <- base; r <- which(runif(n) >= rho[k]); x[r] <- base[r[sample.int(length(r))]]; x })
  colnames(Q) <- paste0("x", seq_len(J)); eta <- drop(Q %*% beta)
  y <- if (family == "gaussian") eta + rnorm(n) else rbinom(n, 1, plogis(eta - mean(eta)))
  list(Q = Q, y = y, d = data.frame(Q, y = y))
}
psi <- function(b) c(sum(b[b > 0]), sum(b[b < 0]))
b0  <- c(.1, -.1, .1, -.1, 0, 0, 0, 0, 0, 0)                       # K2025 base case
qgcss <- function(Q, y, fit = lm.fit) {                            # K2025: 40% training, 60% validation
  tr <- sample(length(y)) <= round(.4 * length(y)); s <- lm.fit(cbind(1, Q[tr, ]), y[tr])$coefficients[-1] > 0
  f <- lm(y[!tr] ~ Q[!tr, ]); b <- coef(f)[-1]; V <- vcov(f)[-1, -1]
  se <- function(k) sqrt(drop(k %*% V %*% k)); c(sum(b[s]), sum(b[!s]), se(as.numeric(s)), se(as.numeric(!s)))
}
par_rep <- function(M, f) do.call(rbind, parallel::mclapply(seq_len(M), function(m) { set.seed(SEED + m); f(m) }, mc.cores = CORES))

# -----------------------------------------------------------------------------
# 4. Table 1 and Figure 1: one dataset, same fit, different answers
# -----------------------------------------------------------------------------
set.seed(11); D1 <- gen(1000, b0); J <- 10; mix <- colnames(D1$Q)
ols <- lm(D1$y ~ D1$Q); bh <- coef(ols)[-1]; e <- rep(1 / J, J)
starts <- list("Package default" = NULL, "Equal weights" = list(e, e),
               "Equal, scaled by 100" = list(100 * e, 100 * e), "Equal, scaled by 0.01" = list(.01 * e, .01 * e))
tab1 <- do.call(rbind, lapply(names(starts), function(k) {
  s <- starts[[k]]
  both <- if (HAS_GWQS) {
    a <- list(d = D1$d, mix = mix, b = 1, validation = 0, seed = 1); if (!is.null(s)) a <- c(a, list(wp = s[[1]], wn = s[[2]]))
    rbind(do.call(run_gwqs, c(list(gWQS::gwqs), a)), do.call(run_gwqs, c(list(gwqs_effect), a, lambda = 1)))
  } else rbind(wqs2i(D1$Q, D1$y, 0, FALSE, 1, 0, s[[1]], s[[2]], TRUE), wqs2i(D1$Q, D1$y, 1, TRUE, 1, 0, s[[1]], s[[2]], TRUE))
  data.frame(model = c("As distributed", "Effect-penalized"), start = k, both)
}))
tab1 <- rbind(tab1[order(tab1$model), ],
              data.frame(model = "Regression on scores", start = "none needed", rss = sum(resid(ols)^2), pos = psi(bh)[1], neg = psi(bh)[2], net = sum(bh), overlap = 0))
RES$tab1 <- tab1; print(tab1, digits = 4, row.names = FALSE)

# Table S4: compiled replica against the package, K2025 call, same seed and split
if (HAS_GWQS) {
  RES$replica <- t(sapply(seq_len(if (QUICK) 3 else 20), function(m) {
    set.seed(SEED + m); D <- gen(500, b0); set.seed(m); a <- wqs2i(D$Q, D$y)
    g <- tryCatch(run_gwqs(gWQS::gwqs, D$d, mix, b = 1, seed = m)[c("pos", "neg")], error = function(e) c(NA, NA)); c(a, g) }))
  colnames(RES$replica) <- c("replica_pos", "replica_neg", "gWQS_pos", "gWQS_neg")
  dif <- abs(RES$replica[, 1:2] - RES$replica[, 3:4])
  cat("replica vs gWQS: datasets agreeing to 0.001:", sum(apply(dif < .001, 1, all), na.rm = TRUE), "of", nrow(dif), " largest difference:", max(dif, na.rm = TRUE), "\n")
}

s1 <- suff(D1$Q, D1$y); set.seed(SEED)
cloud <- t(replicate(if (QUICK) 60 else 300, wqs2i(D1$Q, D1$y, 0, FALSE, 1, 0, exp(rnorm(J, 0, 2)), exp(rnorm(J, 0, 2)), TRUE)))
same  <- !is.na(cloud[, "rss"]) & cloud[, "rss"] < sum(resid(ols)^2) * (1 + 1e-4)   # reached the best fit, to 0.01%
RES$cloud <- cloud; RES$cloud_same <- same
cat("random starts reaching the best fit:", sum(same), "of", length(same), " range of positive effect:", range(cloud[same, "pos"]), "\n")
pdf(file.path(OUT, "figures", "fig1.pdf"), width = 3.5, height = 3.3, pointsize = 8, useDingbats = FALSE)
par(mar = c(3.6, 3.8, .6, .6), mgp = c(2.4, .6, 0), las = 1, tcl = -.25, bty = "l")
lim <- 1.6; ends <- psi(bh)
plot(NA, xlim = c(-lim, .05), ylim = c(-.05, lim + .1), xlab = expression("Negative index effect, " * pi^"-"), ylab = expression("Positive index effect, " * pi^"+"))
segments(ends[2], ends[1], -lim * 1.2, sum(bh) + lim * 1.2, col = "#0072B2", lwd = 2)
points(cloud[same, "neg"], cloud[same, "pos"], pch = 1, cex = .7, col = "#555555"); points(ends[2], ends[1], pch = 19, cex = 1.5, col = "#D55E00")
points(-.2, .2, pch = 4, cex = 1.3, lwd = 2)
legend("topright", bty = "n", pch = c(NA, 1, 19, 4), lty = c(1, NA, NA, NA), lwd = c(2, 1, 1, 2), pt.lwd = c(NA, 1, 1, 2),
       col = c("#0072B2", "#555555", "#D55E00", "black"), pt.cex = c(NA, .7, 1.5, 1.3),
       legend = c("Observationally equivalent values", "Two-index WQS, random starts", "Partial effects (endpoint)", "True partial effects"))
invisible(dev.off())

# -----------------------------------------------------------------------------
# 5. Table 2, Figure 2, Tables S1 and S2: K2025 scenarios
# -----------------------------------------------------------------------------
BOLD <- "Effect-penalized two-index WQS"        # row and legend entry set in bold
methods <- c("Two-index WQS, public code", "Two-index WQS, penalized ensemble", "Effect-penalized two-index WQS", "Partial effects, full sample", "Partial effects, split sample", "Signs known")
est_all <- function(n, beta, rho, ens) {
  D <- gen(n, beta, rho); Q <- D$Q; y <- D$y; f <- lm(y ~ Q); b <- coef(f)[-1]; safe <- function(x) tryCatch(x, error = function(e) c(NA_real_, NA_real_))
  c(safe(wqs2i(Q, y)), if (ens) safe(wqs2i(Q, y, lam = AIC(f), b = 100)) else c(NA, NA),
    safe(wqs2i(Q, y, lam = .5 * sqrt(n), effect = TRUE)), psi(b), qgcss(Q, y)[1:2], sum(b[beta > 0]), sum(b[beta < 0]))
}
scen <- list(
  "n = 300" = list(300, b0, 0), "n = 500" = list(500, b0, 0), "n = 1,000" = list(1000, b0, 0), "n = 10,000" = list(10000, b0, 0))
further <- list(   # K2025 run these at n = 500. The first run here is at n = 10,000, where sampling error is small.
  "Correlation 0.1" = list(b0, rep(.1, 3)), "Correlation 0.6" = list(b0, rep(.6, 3)), "Correlation 0.9" = list(b0, rep(.9, 3)),
  "Negative effect on 1" = list(c(.1, -.2, .1, 0, 0, 0, 0, 0, 0), 0),
  "Negative effect on 4" = list(c(.1, -.05, .1, -.05, -.05, -.05, 0, 0, 0, 0), 0),
  "Negative effect on 8" = list(c(.1, -.025, .1, rep(-.025, 7)), 0),
  "Positive effect 0.3" = list(c(.15, -.1, .15, -.1, rep(0, 6)), 0), "Positive effect 0.6" = list(c(.3, -.1, .3, -.1, rep(0, 6)), 0),
  "Positive effect 1.0" = list(c(.5, -.1, .5, -.1, rep(0, 6)), 0))
scen <- c(scen, unlist(lapply(c(10000, 500), function(n) lapply(further, function(z) c(list(n), z))), recursive = FALSE))
RES$sim <- do.call(rbind, lapply(seq_along(scen), function(i) {
  k <- names(scen)[i]; z <- scen[[i]]; tr <- psi(z[[2]]); A <- par_rep(M, function(m) est_all(z[[1]], z[[2]], z[[3]], m <= M_ENS))
  do.call(rbind, lapply(seq_along(methods), function(i) {
    p <- A[, 2 * i - 1] - tr[1]; q <- A[, 2 * i] - tr[2]; ok <- is.finite(p) & is.finite(q)
    data.frame(scenario = k, n = z[[1]], method = methods[i], rmse_pos = sqrt(mean(p[ok]^2)), rmse_neg = sqrt(mean(q[ok]^2)), bias_pos = mean(p[ok]), bias_neg = mean(q[ok]),
               medae_pos = median(abs(p[ok])), medae_neg = median(abs(q[ok])), wrong_sign = mean(A[ok, 2 * i - 1] < 0 | A[ok, 2 * i] > 0), used = sum(ok))
  })) }))
print(RES$sim[RES$sim$scenario %in% names(scen)[1:4], c("scenario", "method", "rmse_pos", "bias_pos", "medae_pos", "wrong_sign", "used")], digits = 2, row.names = FALSE)

pdf(file.path(OUT, "figures", "fig2.pdf"), width = 7.2, height = 3.2, pointsize = 8, useDingbats = FALSE)
par(mfrow = c(1, 2), mar = c(3.6, 4.6, 1.6, .6), mgp = c(3.1, .6, 0), las = 1, tcl = -.25, bty = "l", oma = c(3.4, 0, 0, 0))
cols <- c("#D55E00", "#E69F00", "#0072B2", "#555555", "#009E73"); pch <- c(17, 2, 19, 1, 0); lty <- c(1, 2, 1, 3, 4)
for (v in c("rmse_pos", "rmse_neg")) {
  X <- RES$sim[RES$sim$scenario %in% names(scen)[1:4], ]
  plot(NA, log = "xy", xlim = c(280, 11000), ylim = c(.018, .4), xaxt = "n", yaxt = "n", xlab = "", ylab = "Root mean squared error")
  axis(1, c(300, 500, 1000, 3000, 10000), c("300", "500", "1k", "3k", "10k")); axis(2, c(.02, .05, .1, .2, .4)); mtext("Sample size", 1, 2.1)
  mtext(if (v == "rmse_pos") "A  Positive effect" else "B  Negative effect", 3, .3, adj = 0)
  lines(c(300, 10000), .125 * sqrt(300 / c(300, 10000)), col = "#BBBBBB", lwd = 1.5)
  for (i in 1:5) { x <- X[X$method == methods[i], ]; lines(x$n, x[[v]], col = cols[i], lty = lty[i], lwd = 1.6); points(x$n, x[[v]], col = cols[i], pch = pch[i]) }
}
par(fig = c(0, 1, 0, 1), oma = c(0, 0, 0, 0), mar = c(0, 0, 0, 0), new = TRUE); plot.new()
legend("bottom", ncol = 3, text.font = c(ifelse(methods[1:5] == BOLD, 2, 1), 1), bty = "n", col = c(cols, "#BBBBBB"), pch = c(pch, NA), lty = c(lty, 1), lwd = 1.6, seg.len = 2.6, text.width = .29, x.intersp = .7,
       legend = c(methods[1:5], "Slope of root-n convergence"))
invisible(dev.off())

# -----------------------------------------------------------------------------
# 6. Table 3: coverage of 95% intervals for the positive partial effect
# -----------------------------------------------------------------------------
cov_cells <- list(list(300, 0, "gaussian"), list(1000, 0, "gaussian"), list(10000, 0, "gaussian"),
                  list(300, rep(.9, 3), "gaussian"), list(1000, rep(.9, 3), "gaussian"), list(10000, rep(.9, 3), "gaussian"), list(1000, 0, "binomial"))
RES$cov <- do.call(rbind, lapply(cov_cells, function(z) {
  tr <- psi(b0)[1]
  A <- par_rep(M, function(m) {
    D <- gen(z[[1]], b0, z[[2]], z[[3]]); f <- glm(D$y ~ D$Q, family = z[[3]]); b <- coef(f)[-1]; V <- vcov(f)[-1, -1]
    s <- as.numeric(b > 0); w <- qnorm(.975) * sqrt(drop(s %*% V %*% s)); p <- partial_effects(b, V)["positive", ]
    h <- if (z[[3]] == "gaussian") qgcss(D$Q, D$y) else {
      t <- sample(z[[1]]) <= round(.4 * z[[1]]); st <- as.numeric(coef(glm(D$y[t] ~ D$Q[t, ], family = "binomial"))[-1] > 0)
      g <- glm(D$y[!t] ~ D$Q[!t, ], family = "binomial"); c(sum(st * coef(g)[-1]), 0, sqrt(drop(st %*% vcov(g)[-1, -1] %*% st))) }
    c(abs(sum(s * b) - tr) <= w, 2 * w, abs(h[1] - tr) <= qnorm(.975) * h[3], 2 * qnorm(.975) * h[3], p["lower"] <= tr & tr <= p["upper"], p["upper"] - p["lower"], p["lower"] > 0)
  })
  data.frame(outcome = z[[3]], correlation = z[[2]][1], n = z[[1]], t(setNames(colMeans(A), c("naive_cov", "naive_width", "split_cov", "split_width", "prop_cov", "prop_width", "prop_excludes_0"))))
}))
print(RES$cov, digits = 3, row.names = FALSE)

# -----------------------------------------------------------------------------
# 7. Table S3: with the published penalty the answer depends on rounding
# -----------------------------------------------------------------------------
lam <- 1000; st <- c(mean(D1$y), 1e-4, -1e-4, sqrt(start_weights(D1$Q, D1$y, s1, lam, TRUE)), sqrt(start_weights(D1$Q, D1$y, s1, lam, FALSE)))
set.seed(SEED); pert <- t(replicate(if (QUICK) 50 else 500, { p <- st; p[-(1:3)] <- p[-(1:3)] * (1 + 1e-9 * rnorm(2 * J)); o <- bfgs(p, s1, lam); c(objective = o$value, pos = abs(o$par[2]), neg = -abs(o$par[3])) }))
RES$penalty <- list(infimum = sum(resid(ols)^2), quantiles = apply(pert, 2, quantile, c(0, .25, .5, .75, 1)))
cat("infimum of penalized objective:", RES$penalty$infimum, "\n"); print(RES$penalty$quantiles, digits = 4)

# -----------------------------------------------------------------------------
# 8. Table 4: NHANES 2001-2002, persistent organic pollutants, telomere length
#    Public teaching file from Gibson et al. (2019). K2025 used the same cycle
#    and the same 18 pollutants with slightly different covariate coding.
# -----------------------------------------------------------------------------
nh <- tryCatch(read.csv(NH), error = function(e) { message("NHANES file not available: ", conditionMessage(e)); NULL })
if (!is.null(nh)) {
  ex <- grep("^LBX.*LA$", names(nh), value = TRUE); cv <- c("bmi_cat3", "edu_cat", "race_cat", "male", "ln_lbxcot", "age_cent", "age_sq", "LBXWBCSI")
  nh <- nh[complete.cases(nh[c("TELOMEAN", ex, cv)]), ]; for (k in c("bmi_cat3", "edu_cat", "race_cat")) nh[[k]] <- factor(nh[[k]])
  score <- function(x) as.integer(cut(x, unique(replace(quantile(x, 0:4 / 4), c(1, 5), c(-Inf, Inf))), include.lowest = TRUE)) - 1
  d <- data.frame(y = log(nh$TELOMEAN), lapply(nh[ex], score), nh[cv]); names(d)[2:19] <- ex
  f <- lm(reformulate(c(ex, cv), "y"), d); pe <- partial_effects(coef(f)[ex], vcov(f)[ex, ex], B = max(B_CV, 4000), seed = SEED)
  RES$nhanes <- list(n = nrow(d), J = length(ex), rss = sum(resid(f)^2), proposed = pe, crit = attr(pe, "crit"), beta = coef(f)[ex], max_vif = max(diag(solve(cor(d[ex])))))
  cat("NHANES n =", nrow(d), " J =", length(ex), " RSS =", RES$nhanes$rss, "\n"); print(pe, digits = 3)
  if (HAS_GWQS) {
    J2 <- length(ex); e2 <- rep(1 / J2, J2); sg <- coef(f)[ex] > 0
    st2 <- list("Package default" = NULL, "Equal weights" = list(e2, e2), "Equal, scaled by 100" = list(100 * e2, 100 * e2), "Equal, scaled by 0.01" = list(.01 * e2, .01 * e2))
    RES$nhanes$wqs2i <- t(sapply(st2, function(s) { a <- list(d = d, mix = ex, covars = cv, b = 1, validation = 0, seed = 1); if (!is.null(s)) a <- c(a, list(wp = s[[1]], wn = s[[2]]))
      tryCatch(do.call(run_gwqs, c(list(gWQS::gwqs), a)), error = function(e) rep(NA_real_, 5)) }))
    print(RES$nhanes$wqs2i, digits = 4)
    # Table S5: effect-penalized fits by size of penalty. The exact row solves the Lasso on the
    # scores by coordinate descent, then takes the same unpenalized final step as gwqs().
    Z <- model.matrix(reformulate(cv, "y"), d); rz <- function(v) lm.fit(Z, v)$residuals
    Xr <- apply(as.matrix(d[ex]), 2, rz); yr <- rz(d$y); G <- crossprod(Xr); g0 <- drop(crossprod(Xr, yr))
    lasso <- function(lam) { b <- solve(G, g0)
      for (it in 1:100000) { o <- b
        for (j in seq_along(b)) { u <- g0[j] - sum(G[j, -j] * b[-j]); b[j] <- sign(u) * max(abs(u) - lam / 2, 0) / G[j, j] }
        if (max(abs(b - o)) < 1e-12) break }
      b }
    lams <- c(.5 * summary(f)$sigma * sqrt(nrow(d)), .2, .02, .002)   # the first is the rule of the simulations, times the residual SD
    RES$nhanes$effect <- do.call(rbind, lapply(lams, function(lam) {
      fits <- t(sapply(st2, function(s) { a <- list(d = d, mix = ex, covars = cv, b = 1, validation = 0, seed = 1, lambda = lam); if (!is.null(s)) a <- c(a, list(wp = s[[1]], wn = s[[2]]))
        tryCatch(do.call(run_gwqs, c(list(gwqs_effect), a)), error = function(e) rep(NA_real_, 5)) }))
      b <- lasso(lam); I <- cbind(drop(Xr %*% pmax(b, 0)), drop(Xr %*% pmin(b, 0))); h <- lm.fit(I, yr); p <- unname(h$coefficients) * psi(b)
      x <- rbind(fits, c(sum(h$residuals^2), p, sum(p), 0)); colnames(x) <- c("rss", "pos", "neg", "net", "overlap")
      data.frame(lambda = lam, start = c(names(st2), "Exact solution"), x, lasso_pos = psi(b)[1], lasso_neg = psi(b)[2], row.names = NULL) }))
    print(RES$nhanes$effect, digits = 4)
  }
  # The proposed intervals under heteroskedasticity-robust covariance matrices
  X <- model.matrix(f); u <- resid(f); lev <- hatvalues(f); A <- solve(crossprod(X)); hc <- function(w) (A %*% crossprod(X * w) %*% A)[ex, ex]
  RES$nhanes$robust <- lapply(list(usual = vcov(f)[ex, ex], HC0 = hc(u), HC1 = hc(u * sqrt(nrow(d) / f$df.residual)), HC3 = hc(u / (1 - lev))),
                              function(V) partial_effects(coef(f)[ex], V, B = max(B_CV, 4000), seed = SEED)[, 1:3])
  print(lapply(RES$nhanes$robust, round, 4))
}

# -----------------------------------------------------------------------------
# 8b. Estimated cut points. One exposure in quartiles, model stated at the
#     population quartiles. With scores cut at the sample quartiles, sqrt(n) times
#     the error of the slope has mean -0.436 * beta in the limit.
# -----------------------------------------------------------------------------
set.seed(SEED)
one_cut <- function(n, b, smp) {
  e <- runif(n); x <- floor(4 * e); y <- b * x + rnorm(n); if (smp) x <- floor(4 * (rank(e) - 1) / n)
  xc <- x - mean(x); s <- sum(xc^2); bh <- sum(xc * y) / s; r <- y - mean(y) - bh * xc; c(bh, sqrt(sum(r^2) / (n - 2) / s)) }
RES$cuts <- do.call(rbind, lapply(c(.1, 1, 3), function(b) do.call(rbind, lapply(c(400, 1600, 6400), function(n) {
  z <- replicate(if (QUICK) 500 else 10000, c(one_cut(n, b, TRUE), one_cut(n, b, FALSE)))
  data.frame(beta = b, n = n, scaled_mean = sqrt(n) * (mean(z[1, ]) - b) / b, mc_se = sqrt(n) * sd(z[1, ]) / sqrt(ncol(z)) / b,
             cover_sample_cuts = mean(abs(z[1, ] - b) <= qnorm(.975) * z[2, ]), cover_population_cuts = mean(abs(z[3, ] - b) <= qnorm(.975) * z[4, ])) }))))
cat("limit of the scaled mean:", -sqrt(2 / pi) * sum(sqrt((1:3) / 4 * (3:1) / 4)) / 2.5, "\n"); print(RES$cuts, digits = 3, row.names = FALSE)

# -----------------------------------------------------------------------------
# 9. LaTeX tables, picked up by the outline when they exist
# -----------------------------------------------------------------------------
num <- function(x, k = 3) { x <- round(x, k); x[x == 0] <- 0; s <- formatC(x, format = "f", digits = k); s <- sub("^-", "$-$", s); ifelse(is.finite(x), s, "--") }
put <- function(file, spec, head, rows) writeLines(c(paste0("\\begin{tabular}{", spec, "}"), "\\toprule", head, "\\midrule", rows, "\\bottomrule", "\\end{tabular}"), file.path(OUT, "tables", file))
row <- function(...) paste(paste(c(...), collapse = " & "), "\\\\")

put("tab1.tex", "llrrrrr", row("Model", "Starting weights", "RSS", "$\\hat\\pi^{+}$", "$\\hat\\pi^{-}$", "Net", "Overlap"),
    apply(tab1, 1, function(r) row(r["model"], r["start"], num(as.numeric(r["rss"]), 2), num(as.numeric(r["pos"])), num(as.numeric(r["neg"])), num(as.numeric(r["net"])), num(as.numeric(r["overlap"]), 2))))
wide <- function(ks, file, n = NULL) {
  X <- RES$sim[RES$sim$scenario %in% ks, ]; if (!is.null(n)) X <- X[X$n == n, ]
  put(file, "llrrrrrr", c(row("", "", "\\multicolumn{3}{c}{Positive effect}", "\\multicolumn{3}{c}{Negative effect}"), "\\cmidrule(lr){3-5}\\cmidrule(lr){6-8}", row("Setting", "Method", "Bias", "RMSE", "Med.\\ AE", "Bias", "RMSE", "Med.\\ AE")),
      unlist(lapply(ks, function(k) { x <- X[X$scenario == k, ]; big <- function(v) ifelse(abs(v) >= 10, "$>10$", num(v))
        c(if (k != ks[1]) "\\addlinespace", sapply(seq_len(nrow(x)), function(i) {
          v <- c(if (i == 1) sub("^n = (.*)$", "$n=\\1$", sub(",", "{,}", k)) else "", x$method[i], big(x$bias_pos[i]), big(x$rmse_pos[i]), num(x$medae_pos[i]), big(x$bias_neg[i]), big(x$rmse_neg[i]), num(x$medae_neg[i]))
          if (x$method[i] == BOLD) v[-1] <- paste0("\\textbf{", sub("$-$", "\\boldmath$-$", v[-1], fixed = TRUE), "}")
          row(v) })) })))
}
wide(names(scen)[1:4], "tab2.tex"); wide(names(further), "tabS1.tex", 10000); wide(names(further), "tabS2.tex", 500)
C <- RES$cov
put("tab3.tex", "lrrrrrrrr", c(row("", "", "", "\\multicolumn{2}{c}{Signs treated as known}", "\\multicolumn{2}{c}{Split sample}", "\\multicolumn{2}{c}{Proposed}"), "\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}", row("Outcome", "Correlation", "$n$", "Cov.", "Width", "Cov.", "Width", "Cov.", "Width")),
    sapply(seq_len(nrow(C)), function(i) row(if (C$outcome[i] == "gaussian") "Continuous" else "Binary", num(C$correlation[i], 1), formatC(C$n[i], big.mark = ",", format = "d"), num(100 * C$naive_cov[i], 1), num(C$naive_width[i], 2), num(100 * C$split_cov[i], 1), num(C$split_width[i], 2), num(100 * C$prop_cov[i], 1), num(C$prop_width[i], 2))))
q <- RES$penalty$quantiles
put("tabS3.tex", "lrrr", row("", "Objective", "$\\hat\\pi^{+}$", "$\\hat\\pi^{-}$"), c(sapply(1:5, function(i) row(c("Minimum", "Lower quartile", "Median", "Upper quartile", "Maximum")[i], num(q[i, 1], 1), num(q[i, 2]), num(q[i, 3]))), "\\midrule", row("Infimum of the objective", num(RES$penalty$infimum, 1), "", "")))
if (!is.null(RES$nhanes)) {
  ci <- function(r) paste0("(", num(r["lower"]), ", ", num(r["upper"]), ")"); p <- RES$nhanes$proposed; w <- RES$nhanes$wqs2i
  put("tab4.tex", "llrrrr", row("Method", "Starting weights", "RSS", "Positive", "Negative", "Net"),
      c(if (!is.null(w)) sapply(seq_len(nrow(w)), function(i) row("Two-index WQS", rownames(w)[i], num(w[i, "rss"], 3), num(w[i, "pos"]), num(w[i, "neg"]), num(w[i, "net"]))),
        "\\addlinespace", row("Proposed, estimate", "none needed", num(RES$nhanes$rss, 3), num(p[1, 1]), num(p[2, 1]), num(p[3, 1])), row("Proposed, 95\\% interval", "", "", ci(p[1, ]), ci(p[2, ]), ci(p[3, ]))))
}
if (!is.null(RES$nhanes$effect)) {
  E <- RES$nhanes$effect; L <- unique(E$lambda)
  put("tabS5.tex", "rlrrrrr", row("Penalty $\\lambda$", "Starting weights", "RSS", "Positive", "Negative", "Net", "Overlap"),
      unlist(lapply(L, function(k) { x <- E[E$lambda == k, ]; c(if (k != L[1]) "\\addlinespace", sapply(seq_len(nrow(x)), function(i)
        row(if (i == 1) sub("0+$", "", formatC(k, format = "f", digits = 3)) else "", x$start[i], num(x$rss[i], 3), num(x$pos[i]), num(x$neg[i]), num(x$net[i]), num(x$overlap[i], 2)))) })))
}
if (!is.null(RES$replica)) put("tabS4.tex", "rrrrr", row("Dataset", "Replica $\\hat\\pi^{+}$", "gWQS $\\hat\\pi^{+}$", "Replica $\\hat\\pi^{-}$", "gWQS $\\hat\\pi^{-}$"),
    sapply(seq_len(nrow(RES$replica)), function(i) { r <- RES$replica[i, ]; row(i, num(r[1], 4), num(r[3], 4), num(r[2], 4), num(r[4], 4)) }))
RES$session <- sessionInfo(); saveRDS(RES, file.path(OUT, "results.rds")); cat("done\n")
