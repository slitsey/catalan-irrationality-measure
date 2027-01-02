# Ancillary files for "Period doubling at every real critical order"

This directory contains the programs that carry out the computer-assisted steps of the paper, their inputs, and the outputs of the runs used for the paper.
Every comparison that enters a proof is made in exact rational or integer arithmetic, or between balls of interval arithmetic (python-flint, Arb).
Floating-point numbers are used only to produce trial data (centers, preconditioners, weights), which are then checked.

## Environment

- Python 3.13, run in isolated mode (`python -I script.py ...`).
- python-flint 0.9.0 (Arb balls), NumPy 2.x (trial data only), the standard library (`fractions`).
- If python-flint is installed in a separate folder, set the environment variable `FEIG_PYLIBS` to that folder; the scripts add it to `sys.path` (this works also in isolated mode). Other paths are relative to the script's own directory.
- Four scripts are bound by SHA-256 in the receipts and are kept byte-identical to the runs: `hyperbolic_large/B/pencil.py`, `hyperbolic_large/C/pencil.py` (the same file), `hyperbolic_large/C/nodal.py` and `hyperbolic_large/E/certE.py`. They still contain absolute paths of the machine used for the runs (a library folder, and for `nodal.py` the folder holding `center.json`); edit these lines to your setup, and note that this changes the hashes, so the binding checks of `certAudit.py` and `clock_audit.py` will then report the change.
- Run times are wall-clock times on one core of the machine used for the paper.

## Steps, scripts and commands

| Paper | Script (command) | What it checks | Output | Time |
|---|---|---|---|---|
| Table 1 (delta(3), delta(5)) | `constants/dsolve.py 3 40:300,80:350,160:450,260:550,360:650` and the same with `5` (uses `feig.py`) | Newton iteration for the fixed point on 360 Chebyshev coefficients at 650 bits and the expanding eigenvalue; not a proof step, used only for the numerical table | `constants/out/d_3_N360_b650.txt`, `d_5_N360_b650.txt` (delta(3) = 6.0846890742..., delta(5) = 8.3443847487...) | minutes |
| Prop. `pr:quadcert` (App. A) | `quadratic_bounds.py` | rational inequalities for the distortion bounds up to order two | `quadratic_bounds.out` ends with PASS | < 1 s |
| Prop. `pr:nounitlog`, band tables | `wholeline.py tables` | the 22 closed bands of orders and their constants | `rerun-2027-01-01/tables.out`, PASS | < 1 s |
| Prop. `pr:unitcert`, orders [2,4] | `wholeline.py low` | box cover of profile data, L1 cost below one; visited 118 405, accepted 21 090, worst cost .9998706865 | `rerun-2027-01-01/low.out` | 152 s |
| Prop. `pr:unitcert`, [4,inf), both slopes | `twoslope.py OUT` | the same for both slopes nu' = nu and nu' = 0 on 22 bands; visited 348 872, accepted 40 406, worst costs .9998933706 and .9522641539 | `twoslope.out`, ends DONE OK | 322 s |
| Prop. `pr:dscert` (delta' != 0 on (1,3/2], the two bounds psi < .98 and I_Psi < .58) | `delta_small/ipsi_check.py` | interval (mpmath.iv) cover of the region 0 < eps <= 1/2, eps/1.8 <= lambda <= min(.3, sqrt(.21 eps)); 1159 boxes; largest bounds .964 and .57997 | `delta_small/ipsi_check.out`, PASS | 25 s |
| Prop. `pr:midcert` (delta' != 0 on [3/2,4]) | `delta_bernstein.py` | Chebyshev Taylor models in two variables, Bernstein coefficients of degree 64, exact integers; includes the repaired constants (20a), (20b) and the test g_- - nu/2 > 0 | `delta_bernstein.out`, prints "ADD-A: repaired (20a),(20b) and g-n/2 certified", exit 0 | 7 min 10 s |
| Prop. `pr:qcert` (q convex in 1/d on [27/20,9/4]) | `qcert/cert_interval.py` (one run per interval), `qcert/assemble.py`, `qcert/identify.py` | Newton-Kantorovich test on nine intervals, uniqueness radii, L_nunu >= 4.2544, signs of L', identification at d = 2 | `qcert/out/v*.json`, `assemble.txt`, `identify.txt` | 26-95 s per interval; 6 s per interval in load mode |
| Prop. `pr:hypBcert` (hyperbolicity, (1,5/4]) | `hyperbolic_small/small_d_exact.py` | one rational inequality in fractions | `small_d_exact.out`, PASS | < 1 s |
| Prop. `pr:hypCD`, [5/4,31/20] | `hyperbolic_small/theoremC.py cert 5/4 3/2`, `... cert 3/2 31/20` | closed-form inequality on (d, lambda) boxes, 100-bit balls; 776 and 734 boxes | `repaired_RC1.out`, `repaired_RC2.out`, PASS | < 1 s each |
| Prop. `pr:hypCD`, [31/20,87/50] | `hyperbolic_small/theoremD.py 31/20 33/20`, `33/20 17/10`, `17/10 87/50` | the same with complex kernels on (d, lambda, theta, N(1)) boxes, 80-bit balls | `repaired_RD1.out`-`RD3.out`, PASS | 222 s, 435 s, 853 s |
| Prop. `pr:pencilcert` ([87/50,10]) | `hyperbolic_large/B/verify.py TAG` for the tags of `B/segs.txt`, using `pencil.py` | Newton-Kantorovich test, identification and pencil test on 6465 cells, 96-bit balls | `B/rec/*.json`, `B/log-*.out` | 10 465 CPU s in all |
| Prop. `pr:profile` (profile for d >= 10) | `hyperbolic_large/C/`: `tube.py cover ...`, `clock_check.py cover ...`, `inverse.py cover ...`, `separation.py tight ...`, `clock_grid.py check`, `clock_audit.py` | graph residuals (27), domain bounds, inverse bounds (28) at 120 nodes per panel, window constants, tube separation (31) on nine panels | receipts `uniform-*.json`, `extent-*.json`, `inverse-*.json`, `refined-*.json`; `clock_audit.py` prints REAL CLOCK SEPARATION PASS | minutes per panel |
| Prop. `pr:hlcert` (d >= 10) | `hyperbolic_large/D/certD.py`, `hyperbolic_large/E/certE.py` | the inequalities (4) and the closed-form constants (137 checks); the 90 Bernstein inequalities (9), 320-bit balls | `D/certD.out`, `E/rec/E-*.json`, `E/log-*.out` | 2 s; 27 s to minutes per panel |
| Binding audit of the large-order chain | `hyperbolic_large/certAudit.py` | hashes, coverage of [87/50,10], receipts of C and E bound to the same graph files, reruns `clock_audit.py` | `certAudit.out`, prints CERT AUDIT PASS | minutes |

The input `center.json` is the enclosure of the limiting return at infinite order certified in the companion paper (Hexagon 2612.05228); `clock_audit.py` compares the graph at b = 0 with it.
The band constants used by all steps for orders d >= 2 are the rows of the list `bands` in `wholeline.py`; `hyperbolic_large/A/wholeline.py high` reruns the containment search for the rows with d >= 10 (`A/wholeline-high.out`).

## Negative controls

Each large computation has a control that must fail, and does:
`hyperbolic_large/B/negB.py` (a cell with a genuine kernel on the circle, a wrong center, a wrong identification), `hyperbolic_large/C/negC.py` (tightened residual and limit claims, wrong inverse), `hyperbolic_large/E/negctl-budget14-p8.out` (a tightened budget on panel 8), and the ball checks of `certD.py`, each tested against its own midpoint.
The scripts of `hyperbolic_small` fail on the ranges [3/2,8/5] (theoremC) and [87/50,7/4] (theoremD).
Note that these scripts print FAIL but exit with code 0 on failure; a run is judged by its PASS line.

## Hash binding

`hyperbolic_large/B/verify.py` and `certB.py` check the SHA-256 of `pencil.py` (a09b5d84fbc39d2849b30f81c70573d81597404eee627ef5eed5fae709eb6951), and the receipts in `C` and `E` record the SHA-256 of the graph files `C/clock-*.json`.
`certAudit.py` checks all of these.

## Not part of the deposit

The folder `../src-v3/` next to this directory is a local copy of the source of the companion paper used while moving material; it is excluded from any deposit.

## Implementation notes for wholeline.py and twoslope.py

The paper (Appendix B, Section 'The tests') states the tests mathematically. The following is the earlier code-level description, with the function and argument names of the two scripts, kept here for readers of the code (LaTeX source).

```latex
\subsection{The tests of the script}\label{su:unitscript}

This subsection lists every test that \texttt{wholeline.py} and \texttt{twoslope.py} apply, in the notation of Sections~\ref{su:unitstart}--\ref{su:unitgreen}, with the name of the function that applies it.
The two scripts share every function except the acceptance rule of the search, described in (C7) below.
A quantity \(x\) carried as an interval is written \([\underline x,\overline x]\).
Every formula below is evaluated as an interval enclosure with the outward rounding of Section~\ref{su:unitcert}.
The helpers \texttt{dn} and \texttt{up} round a product down and up, and \texttt{div} and \texttt{ceil} round a quotient down and up.
The function \texttt{expbox} encloses \(\eul^x\) for \(0\le x\le4\), and \texttt{logbox} encloses \(\log x\).
For \(\beta=b/2\), the function \texttt{hyper}\((b)\) encloses \(\tanh\beta/\beta\), \((\beta/\sinh\beta)^2\), \(\operatorname{sech}^2\beta\) and \(\tanh\beta\).
The first three pairs are returned lower endpoint first, whereas the pair for \(\tanh\beta\) is returned upper endpoint first.
At \(b=0\) the four intervals are the singletons \(1,1,1,0\).
A test is one comparison of two integers, strict or not as written.

\emph{Band constants.}
Each row of the list \texttt{bands} describes one band \([d_0,d_1]\) of orders, with \(d_1=0\) standing for \(\infty\).
After \(d_0\) and \(d_1\) it gives, in units of \(10^{-3}\), the constants
\(\lambda_{\min}\), \(\mathsf T_1\), \(\mathsf T_2\), \(\mathsf v_{\max}\), \(\tau_1\), \(\tau_2\), \(D_1\), \(h_2\), \(\ell_b\), \(F_L\), \(K_L\), \(F_R\), \(K_R\), \(\omega_b\), \(\mathsf v_b\), \(C\), \(z\) and \(g_{\min}\), and then \(s_{\max}\) in units of \(10^{-4}\).
The entries \(F_L,K_L,F_R,K_R,C,z\) are used only from order \(30\), and they are zero below.
The main program fixes \(g_{\max}\), \(g_L\) and \(p_*\) by the order.
From order \(30\) these are \(.192\), \(.145\) and \(p_*=.009,.011,.013,.015\) from orders \(100,60,40,30\).
Below order \(30\) the triples \((g_{\max},g_L,p_*)\) are \((.192,.145,.022)\) on \([20,30]\), \((.205,.155,.029)\) on \([16,20]\), \((.230,.176,.036)\) on \([12,16]\), \((.255,.208,.050)\) on \([8,12]\) and \((.370,.290,.085)\) on \([4,8]\).

\emph{Boxes and subdivision (\texttt{search}).}
A box is a product of intervals for \(\mathsf T\), \(m\), \(\mathsf v\), \(m_1'\) and \(\nu\), named \texttt{t,T}, \texttt{m,M}, \texttt{v,V}, \texttt{k,K} and \texttt{nu,eps} in the script.
The root box of a band is \(\mathsf T\in[2.197,7.476]\), \(m,m_1'\in[0,\omega_b]\), \(\mathsf v\in[0,\mathsf v_b]\) and \(\nu\in[1/d_1,1/d_0]\), with \(\underline\nu=0\) on \([100,\infty)\).
On \([2,4]\) it uses \(\omega_b=2.165\) and \(\mathsf v_b=1.172\).
The search takes boxes from a stack and passes each to \texttt{bounds}.
If \texttt{bounds} returns nothing, the box is discarded.
Otherwise its row goes to \texttt{short} on \([2,4]\) and to \texttt{verify} on the bands.
The box is accepted if a cost is returned and it is strictly below \(9999/10000\).
Otherwise the box is split.
The split coordinate is the one of largest width relative to the tolerances \(.023\), \(.005\), \(.007\), \(.095\) and \(.003\) for \(\mathsf T\), \(m\), \(\mathsf v\), \(m_1'\) and \(\nu\), and \(\nu\) is a candidate only below order \(8\).
The children are \([\underline x,c]\) and \([c,\overline x]\), with \(c\) the integer midpoint.
If the chosen integer width is less than the floor of its integer tolerance divided by eight, the script prints \texttt{Unresolved} and stops with an error.
Otherwise the search asserts at the end of each band that at least one box was accepted.
No such stop occurs.

\emph{Necessary relations (\texttt{bounds}).}
Every rejection in this function means that no datum in the box satisfies a relation of Section~\ref{su:unitpick}.
Put \(\omega_0=\nu\mathsf T\), \(\overline\omega_*=1+\overline\omega_0^2/12\) and \(q=\eul^{-\mathsf T/2}\).
\begin{enumerate}
\item[(R1)] Reject if \(\underline m>\overline\omega_*\), \(\underline{\mathsf v}>\overline m(\overline\omega_*-\underline m)\), \(\overline{m_1'}\,\overline m<\underline{\mathsf v}\), \(\underline{m_1'}>\overline\omega_*\) or \((\overline\omega_*-\underline{m_1'})(\overline\omega_*-\underline m)<\underline{\mathsf v}\).
Then replace \(\overline{m_1'}\) by \(\min(\overline{m_1'},\overline\omega_*)\).
\item[(R2)] The inner function \texttt{jet} encloses \(D^\Phi_x\), \(Q^\Phi_x\), \(m_x\) and \(v_x\) for \(x\) in a subinterval of \([0,1]\).
The script first clips the upper argument to \(1\) and asserts \(0\le\underline x\le\overline x\).
It encloses \(w=w_*(x)\) by the factor \(\tanh\beta/\beta\), and each \(\mathsf e_j\) between \((1+wm_1')^{-j}\) and \(1-(m_1'/\omega_*)(1-(1+\omega_*w)^{-j})\).
It evaluates the four formulas of Section~\ref{su:unitpick}, using also \(D_w\ge1\), \(-N_{F_*}/2\ge0\), \(S_{F_*}/6\ge\mathsf v\mathsf e_4/Q_w^2\) and \(S_{F_*}/6\le\mathsf v\).
It then multiplies by the four factors of Section~\ref{su:unitpick}.
\item[(R3)] With \texttt{jet} at \(x=1\), enclose \(h=Q^\Phi_1/(\mathsf TD^\Phi_1)\) and \(C_0\).
Reject if \(\underline{v_1}+(\underline{C_0}+\underline{\mathsf v})\underline q^2+\underline{C_0}\,\underline h^2>\overline{\mathsf v}\) or \(\overline{v_1}+(\overline{C_0}+\overline{\mathsf v})\overline q^2+(\overline{C_0}+\overline{\mathsf v})\overline h^2<\underline{\mathsf v}\).
This is the variance identity with \(0\le v_z\le\mathsf v\).
\item[(R4)] Start with \(\tau\in[.140,1]\), or \(\tau\in[.320,1]\) from order four.
Five times, intersect with \(\lambda Q^\Phi_\theta/D^\Phi_\theta\), where \(\lambda=\eul^{-\omega_0/2}\) and \(\theta\in[\underline\tau/\overline{\mathsf T},\overline\tau/\underline{\mathsf T}]\).
\item[(R5)] Enclose \(M_0=\tau\eul^\tau/D^\Phi_\theta\) and \(D=\mathsf T/2+\log(M_0D^\Phi_1/\mathsf T)\), and intersect \(D\) with \([\underline\tau,3.75]\).
Reject if \(\underline D>\overline{\mathsf T}/2\).
\item[(R6)] Four times, with \texttt{jet} at \(D/\mathsf T\): intersect \(M_0\) with \(D/D^\Phi_z\) and \(q\mathsf T\eul^D/D^\Phi_1\), and \(h\) with \(qDD^\Phi_z/Q^\Phi_z\).
Intersect \(m_1\) with \(m(1-q)+q\mathsf T/2-h(\mathsf T-2m_z)/2\), and then \(m\) with the same equation solved for \(m\).
Update the lower endpoint only when \(\underline{\mathsf T}\ge2\overline{m_z}\), and the upper endpoint only when \(\overline{\mathsf T}\ge2\underline{m_z}\).
The variance tests use the original box endpoints of \(\mathsf v\) and the newly enclosed \(v_z\).
Repeat the test (R3) with \(v_z\in[\underline{v_z},\overline{v_z}]\) from \texttt{jet}.
Intersect \(D\) with \(M_0D^\Phi_z\) and \(hQ^\Phi_z/(qD^\Phi_z)\), and reject if \(\underline D>\overline{\mathsf T}/2\).
\item[(R7)] Twice, invert \(\tau\eul^\tau=M_0D^\Phi_\theta\) by the mean value theorem at the midpoint of the \(\tau\) interval, with derivative between \((1+\underline\tau)\eul^{\underline\tau}\) and \((1+\overline\tau)\eul^{\overline\tau}\).
\item[(R8)] Record \(\gamma(\tau)\le2\overline{m_\theta}/\underline{\mathsf T}\).
For \(v_1-\omega_0^2/12\), take the smaller of the upper bound for \(v_1\) from \texttt{jet} and the upper bound from the last variance test, then subtract the lower bound for \(\omega_0^2/12\).
Replace \(\overline\nu\) by \(\min(\overline\nu,-2\log(\underline\tau\,\underline{D^\Phi_\theta}/\overline{Q^\Phi_\theta})/\underline{\mathsf T})\), from \(\nu=-2\log\lambda/\mathsf T\), and reject if \(\overline\nu<\underline\nu\).
\end{enumerate}
Each step also rejects when an intersection is empty.
The row passed on holds intervals for \(\mathsf T,m,\mathsf v,\tau,D,m_1,h,m_z,q,\nu\), the bound \(\overline\omega_*\) and the two recorded upper bounds.

\emph{Cost from order four (\texttt{verify}).}
A failed test returns nothing, and the box is split.
\begin{enumerate}
\item[(C1)] Fail unless \(\mathsf T\in[\mathsf T_1,\mathsf T_2]\), \(m\in[.320,.610]\), \(\mathsf v\in[.030,\mathsf v_{\max}]\), \(\tau\in[\tau_1,\tau_2]\), \(D\in[D_1,2.730]\), \(h\in[.100,h_2]\), \(m_1\in[.185,.620]\), \(m_z\in[.300,.620]\) and \(\overline D-\underline\tau\le\ell_b\).
These are the hypotheses under which \texttt{paired} or \texttt{distortion} proves the bounds of Section~\ref{su:unitdistortion} for the band.
\item[(C2)] Put \(\mathcal E=0\) if \(2\underline{m_z}\ge\overline{\mathsf T}\,\overline\nu\), and \(\mathcal E=\overline\nu^2\overline D/2\) otherwise.
Fail unless \(2\underline{m_z}/\overline{\mathsf T}-\mathcal E\ge g_{\min}\) and \(2\overline m/\underline{\mathsf T}+\mathcal E\le g_{\max}\).
Fail unless the recorded bound for \(\gamma(\tau)\), plus \(\overline\nu^2(\overline D-\underline\tau)/2\) when \(\mathcal E\ne0\), is at most \(g_L\).
\item[(C3)] Put \(B_*=6\overline{\mathsf v}/\underline{\mathsf T}^2\).
From order \(30\), fail if \(B_*>s_{\max}\).
In every band, fail unless \((4\overline\omega_*+\overline\omega_0^2)B_*/(\underline{\mathsf T}(1-\overline\nu^2+2B_*))\le p_*\).
\item[(C4)] Enclose \(I_1\) and \(J_1-1=2m_1/(\mathsf Th)\), and fail if \(\overline{I_1}>5\) or \(\overline{J_1}-1>3\).
Enclose \(a\), \(b\), \(c_0\) and \(e\) of Section~\ref{su:unitrows}.
In \(b\), fail if the lower bound of \(-\mathsf T+\tau/q+l/h\) is negative, and multiply it by \(\underline\nu\) and \(\overline\nu\).
In \(e\), multiply the bracket \(-2+I_1\tau+J_1l\) by \(\underline\nu\) or \(\overline\nu\) according to its sign.
Fail unless \(\underline a\), \(\underline b\), \(\underline{c_0}\), \(\underline e\) and \(\underline{\Delta_0}=\underline b\,\underline{c_0}-\overline a\,\overline e\) are positive.
Put \(\overline{\Delta_0}=\overline b\,\overline{c_0}-\underline a\,\underline e\).
\item[(C5)] For a row pair \((X_1,Y_1)\) given by intervals, \(P_0\) lies between \(\underline e\,\underline{X_1}-\overline b\,\overline{Y_1}\) and \(\overline e\,\overline{X_1}-\underline b\,\underline{Y_1}\), each divided by \(\underline{\Delta_0}\) or \(\overline{\Delta_0}\) according to its sign.
Also \(|\kappa|\le\max(0,\overline{c_0}\,\overline{X_1}-\underline a\,\underline{Y_1},\overline a\,\overline{Y_1}-\underline{c_0}\,\underline{X_1})/\underline{\Delta_0}\).
The controls are those of Section~\ref{su:unitrows}.
On \((0,\tau)\) they are \((\mathsf c,\kappa)=(-1,0)\) and the limit at \(\tau\), obtained from the pair \((R_0\tau^2/2,I_1\tau^2/2)\) with \(\mathsf c=-P_0-1\).
On \((\tau,D)\) they are the limit at \(\tau\), the response to \(((\mathsf T-\tau)(\mathsf T-D)/2,\mathsf T-\tau)\) and the response to \(((\mathsf T-D)^2/2,\mathsf T-D)\).
On \((D,\mathsf T)\) they are the last of these, the response to \((0,(\mathsf T-D)/2)\) and zero.
The function \texttt{split} replaces each triple \(A,B,C\) by \(A\), \((A+B)/2\), \((A+2B+C)/4\), \((B+C)/2\), \(C\).
\item[(C6)] For each of the twelve controls, take \(a_*,b_*,M_*\) and \((W_L,W_R,\text{leading})\) as in Section~\ref{su:unitrows}, with leading terms \(\overline q\), \(\overline h\) and \(0\).
The inner function \texttt{arm} gives
\[
\begin{aligned}
 \mathcal L_L&=F_L\bigl[2(2\overline m(1-\underline q)\overline\tau/\underline{\mathsf T}-2\underline q)+2.137\,\overline\nu\,\overline\tau\bigr],\\
 \mathcal L_R&=F_R\bigl[2((2\overline{m_1}/\underline{\mathsf T}+\overline h)\overline l-2\underline h)+2.137\,\overline\nu\,\overline l\bigr],\\
 \mathcal K_L&=2K_L\overline\nu\bigl[2\overline m(1-\underline q)/\underline{\mathsf T}-(\zeta_L-\overline\nu)_+^2/(2\zeta_L)\bigr],\qquad\zeta_L=\underline q/\overline\tau,\\
 \mathcal K_R&=2K_R\overline\nu\bigl[2\overline{m_1}/\underline{\mathsf T}+\overline h-(\zeta_R-\overline\nu)_+^2/(2\zeta_R)\bigr],\qquad\zeta_R=\underline h/\overline l,
\end{aligned}
\]
with \(\overline l=\overline D-\underline\tau\).
These are \eqref{eq:Splus} and \eqref{eq:aSplus} with the arm data of Section~\ref{su:unitpick}.
The scale factor \(\mathcal K_c\) is the upper bound for the first fraction in the signed integral of Section~\ref{su:unitscale}, plus \((\overline{\mathsf v}/\underline{\mathsf T})\sum_{i=0}^{11}\pi_i\), plus \(\mathcal K_L+\mathcal K_R+\overline\nu^2/\underline h+\overline{\mathsf T}\,\overline\nu^3\).
Here \(\pi_i\) is the upper positive part of \(4u(1+\overline mu)(1/(1+u)-r_1)-2\) on \([i/12,(i+1)/12]\), and \(r_1=\underline{a_1}\max(0,\underline{m_1}-\overline\omega_0\tanh(\overline\omega_0/2)/2)\).
Replace \(\mathcal L_L\), \(\mathcal L_R\) and \(\mathcal K_c\) by their positive parts.
The cost of a control is
\[
 \text{leading}+W_L\mathcal L_L+W_R\mathcal L_R+|\kappa|\,\mathcal K_c+\overline\nu^2\bigl(W_L\overline\tau^2/2+W'(\overline{\mathsf T}-\underline\tau)^2/2+\chi\,(b_*-a_*)_+\overline l(\overline{\mathsf T}-\underline\tau)\bigr),
\]
with \(W'=a_*\) on the first two zones and \(W'=M_*\) on the last, and \(\chi=1\) exactly on \((\tau,D)\).
This is \eqref{eq:unitcost} with \(\nu'=\nu\), and \texttt{verify} returns the largest of the twelve costs.
\item[(C7)] \emph{The second slope (\texttt{twoslope.py}).}
For the slope parameter \(\nu'=0\) the function \texttt{verify} is run a second time on the same row with the following changes and no others.
In (C4) the entries \(b\) and \(e\) are enclosed without their bracket terms, that is \(b=1/h-2\) and \(e=J_1-1\), and the sign test on the bracket of \(b\) is omitted.
In (C6) the factors \(\mathcal K_L\) and \(\mathcal K_R\) are replaced by zero, and the scale factor is \(\mathcal K_c\) without \(\overline{\mathsf T}\,\overline\nu^3\) and with \(2\overline\nu^2\) added.
These are the rows and the cost \eqref{eq:unitcost} with \(\nu'=0\): the slope charges vanish and the drift of Lemma~\ref{le:drift} costs \(2\nu^2|\kappa|\le2\overline\nu^2|\kappa|\).
The search of \texttt{twoslope.py} accepts a box only if both runs of \texttt{verify} return a cost strictly below \(9999/10000\).
Otherwise the box is split as before.
\end{enumerate}

\emph{Cost on \([2,4]\) (\texttt{short}).}
\begin{enumerate}
\item[(G1)] Fail if \(\underline D\le\overline\tau\), \(\underline{\mathsf T}\le\overline D\) or \(\underline h\le0\).
Put \(\overline\lambda=\eul^{-\underline\nu\,\underline{\mathsf T}/2}\) and \(\mathsf H_*=\overline h/\underline q\), and fail if \(\overline\nu\mathsf H_*\ge1\) or \(\overline\lambda\ge1\).
Put \(g_{\max}=2\overline m/\underline{\mathsf T}+\overline\nu^2\overline D/2\), and fail if \(g_{\max}\ge1\).
Put \(U_K=\max(1+g_{\max}\overline\lambda,1/(1-\overline\lambda^2))\), and let \(p_*\) be the left side of the last test of (C3).
For \(\mathsf A\in[-\alpha,\beta]\) put \(F=\max(1+\alpha/2,\beta/2-1+1/\beta)\) if \(\beta>1\) and \(F=1+\alpha/2\) otherwise, and \(K=\max(1+\alpha,\beta-1)\).
Use \(\alpha=\overline\tau(1+\mathsf H_*(g_{\max}+p_*))\) and \(\beta=\overline\tau\mathsf H_*(U_K+p_*)\) on the left, and \(\alpha=\overline lp_*\) and \(\beta=\overline l(U_K+p_*)\) on the right.
\item[(G2)] The inner function \texttt{hyp} encloses \(\mathcal P_\nu\), \(\mathcal Q_\nu\) and \(\mathcal C_\nu\) on a distance interval, with \(\underline\nu\) in the lower and \(\overline\nu\) in the upper bound.
Enclose \(a\) and \(c_0\) of Section~\ref{su:unitgreen}.
Enclose \(b\) by the smaller and the larger of its two values with \(\underline\nu\) and \(\overline\nu\) as the factor of the bracket.
Enclose \(e\) by choosing that factor according to the sign of the bracket.
Fail unless \(\underline a\), \(\underline b\), \(\underline{c_0}\) and \(\underline{\Delta_0}=\underline b\,\underline{c_0}-\max(\overline a\,\overline e,\underline a\,\overline e)\) are positive.
\item[(G3)] For a row pair, \(|P_0|\) is at most the larger of the upper bounds of \(eX_1-bY_1\) and \(bY_1-eX_1\), divided by \(\underline{\Delta_0}\), and \(|\kappa|\) is bounded as in (C5).
The controls are the response to \((R_0\mathcal P_\nu(\tau),I_1\mathcal P_\nu(\tau))\) at \(\tau^-\) and the response to the pair of Section~\ref{su:unitgreen} at \(\tau^+\).
The script fails if the lower bound of either coordinate of the second pair is negative.
On \((\tau,D)\) the middle control has the middle controls of \(\mathcal P_\nu(\mathsf T-\sigma)\) and of \(\mathcal Q_\nu(\mathsf T-\sigma)+\mathcal Q_\nu(D-\sigma)\) as coordinates, the middle control of \(\mathcal P_\nu(D-\sigma)\) being zero.
At \(D\) the pair is \((\mathcal P_\nu(\mathsf T-D),\mathcal Q_\nu(\mathsf T-D))\).
On \((D,\mathsf T)\) the middle control has the middle controls of \(\mathcal P_\nu(\mathsf T-\sigma)\) and \(\mathcal Q_\nu(\mathsf T-\sigma)\) as coordinates.
The inner function \texttt{middle} evaluates the middle controls of Section~\ref{su:unitgreen}.
The script fails if \(\underline{\mathsf T}-\overline\tau<\overline{\mathsf T}-\underline D\).
\item[(G4)] Compute \(\mathcal L_L,\mathcal L_R,\mathcal K_L,\mathcal K_R\) as in (C6), with the positive part of each bracket of \(\mathcal L_L\) and \(\mathcal L_R\).
Replace them by the smaller of these and \(2F_L\overline\tau\mu_0\), \(2F_R\overline l\mu_1\), \(2K_L\overline\nu\mu_0\), \(2K_R\overline\nu\mu_1\), where
\[
\begin{gathered}
 \mu_0=\frac{4B_*}{3\underline\nu},\\
 \mu_1=\frac{2B_*(2-3\underline{b_\nu}+\underline{b_\nu}^3)}{3\underline\nu}+\frac{(1-\underline\nu^2)\overline h\,\overline l}2,\qquad\underline{b_\nu}=\tanh(\underline\nu\,\underline{\mathsf T}/2).
\end{gathered}
\]
These are the direct bounds of Section~\ref{su:unitgreen}.
The scale factor \(\mathcal K_c\) is the smaller of two bounds.
The first is the positive part of the bound of (C6) with \(\overline\nu^2/\underline h\) as the last term and without the term \(\overline{\mathsf T}\,\overline\nu^3\).
The second is \(\mathcal K_L+\mathcal K_R+12\overline{\mathsf v}\,\overline{a_1}(1+\overline m\,\overline{a_1})/\underline{\mathsf T}\).
\item[(G5)] For a control with \(|P_0|\le P\) and \(|\kappa|\le K\), put \(W_L=\overline{\mathcal C_\nu(\tau)}(P+\chi_L)+\overline\nu^3\,\overline{\mathcal Q_\nu(\tau)}K\) and \(W_R=\overline{\mathcal C_\nu(l)}(P+\chi_R)+\overline\nu^3\,\overline{\mathcal Q_\nu(l)}K\).
Here \(\chi_L=1\) exactly on \((0,\tau)\) and \(\chi_R=1\) exactly on \((\tau,D)\).
The cost is \(\text{leading}+W_L\mathcal L_L+W_R\mathcal L_R+K\mathcal K_c\).
The zone \((0,\tau)\) carries the control at \(\tau^-\).
The zone \((\tau,D)\) carries the controls at \(\tau^+\), at the middle and at \(D\).
The zone \((D,\mathsf T)\) carries the controls at \(D\) and at the middle.
The last cost \(c_{\mathrm{mid}}\) is replaced by \(c_D+\varpi(c_{\mathrm{mid}}-c_D)_+\), with \(c_D\) the cost at \(D\) in that zone and \(\varpi\) the upper bound of \(\mathcal C_\nu/(1+\mathcal C_\nu)\) at \((\mathsf T-D)/2\).
The function returns the largest cost.
\end{enumerate}

\emph{Distortion below order \(30\) (\texttt{paired}).}
Put \(\overline\lambda=\eul^{-\mathsf T_1/(2d_1)}\) and cover \([0,\ell_b]\) by cells of length \(.001\).
On a cell \([x_0,x_1]\) put \(\overline{r_2}=\overline\lambda(1-\eul^{-x_1})\) and \(\underline{r_2}=\lambda_{\min}(1-\eul^{-x_0})\).
Then \(\mathsf H\le\overline\lambda\eul^{-x_0}/(1+g_{\min}\underline{r_2})\), \(\mathsf H\ge\lambda_{\min}\eul^{-x_1}/(1+g_{\max}\overline{r_2})\) and \(|K|\le k=\overline{r_2}(1-g_{\min}\overline{r_2}/2+(g_{\min}\overline{r_2})^2/3)\).
Also \(\mathsf H(K)\le\overline\lambda\eul^k/(1-g_L(\eul^k-1))\), and \(f_2\le\min(\overline\lambda^2,\overline{\mathsf H}\,\overline{\mathsf H(K)})\).
The constant \(U_K\) is the maximum of \(1+g_{\max}\overline\lambda\) and, over the cells, of \((1-(1-g_{\max})\underline{\mathsf H}-g_{\min}\overline{f_2})/(1-\overline{f_2})\).
With \(\mathsf H_*=\overline\lambda\eul^{\tau_2}/(1-g_L\overline\lambda(\eul^{\tau_2}-1))\), the script asserts \(\mathsf H_*<3\) and \(1-(1-g_{\max})\overline\lambda\ge g_{\min}\).
It forms the intervals \([-\tau_2(1+\mathsf H_*(g_L+p_*)),\tau_2(\mathsf H_*(U_K-g_{\min}+p_*)-1)]\) and \(\ell_b[-p_*,U_K+p_*]\) of Section~\ref{su:unitdistortion}.
The formulas of (G1) give \(F_L,K_L,F_R,K_R\), rounded up to units of \(10^{-3}\).

\emph{Distortion from order \(30\) (\texttt{distortion}).}
Cells of length \(.001\) cover \([-\tau_2,\ell_b]\) in the signed distance \(x\) from \(\tau\).
On each cell the script encloses \(u=(1-\eul^{-x})/x\) by monotonicity, with the value \(1\) at \(x=0\).
It bounds the gap \((\lambda-\mathsf H)/x\) below at \(b=g_{\min}\) and \(\lambda=\lambda_{\min}\), and \(L_K\) by the series of Section~\ref{su:unitdistortion}.
It bounds \(\mathsf H_*\) by \(\eul^{|x|}/(1-v_1)\) on the left and by \(1\) on the right, and asserts \(\mathsf H_*\le3.4\).
With \(B_K=.420L_K/(1-zxL_K)\), it asserts
\[
 \bigl[(C/2-1)(1-.145)/2+xB_K\bigr]\frac{\lambda-\mathsf H}x-B_K+\frac{.420}{1+zx}-C\Bigl(\frac1{12}+\frac{s_{\max}\mathsf H_*^2}6\Bigr)>0,
\]
with each term replaced by its lower bound on the cell.
If the bracket can be negative, the script asserts that the cell is on the left and uses the upper gap of Section~\ref{su:unitdistortion}.

\emph{Band checks (\texttt{tables} and \texttt{initial}).}
The function \texttt{tables} uses exact rationals and \(\overline\omega_0=7.476/d_0\).
For every band it checks \(\lambda_{\min}\eul^{\overline\omega_0/2}<1\), \(1+\lambda_{\min}>\eul^{.32}\), \(1+\overline\omega_0^2/12<\omega_b\) and \((1+\overline\omega_0^2/12)^2<4\mathsf v_b\).
So the root box contains every datum, since \(\omega_*\le1+\omega_0^2/12\) and \(\mathsf v\le\omega_*^2/4\).
From order \(30\) put \(\overline\beta=(C/2-1)(1.145)/(1+\lambda_{\min})\).
It checks \(C-\overline\beta\ell_b>0\), and for the intervals \([-\alpha,\beta]\) of \(\mathsf A\) given by
\[
\begin{aligned}
 \alpha_L&=\tau_2(1+3.4(.145+p_*)),\qquad \beta_L=C+\overline\beta\tau_2+\frac{.42\tau_2^2}{1-z\tau_2}+3.4p_*\tau_2,\\
 \alpha_R&=\ell_bp_*,\qquad \beta_R=\max\Bigl(C,C-(C/2-1)(1+\lambda_{\min}g_{\min})\frac{\ell_b}2+\frac{.42\ell_b^2}{1+z\ell_b}\Bigr)+\alpha_R,
\end{aligned}
\]
it checks \(\beta>1\), \(1+\alpha/2\le F\), \(\beta/2-1+1/\beta\le F\), \(1+\alpha\le K\) and \(\beta-1\le K\) on each side.
On \([2,4]\) it checks \(1+3.738^2/12<2.165\), \((1+3.738^2/12)^2<4\cdot1.172\) and \(1+\eul^{-3.738/2}>\eul^{.14}\).
The last comparison is made with \(1+1/E_+(3.738/2)>E_+(.14)\), where \(E_+(x)=\sum_{j=0}^{24}x^j/j!+2x^{25}/25!\) for \(0\le x\le2\); the band exponential tests use the same upper bound.
For the band joins the loop starts with previous endpoint \(0\), checks each \(d_1\) against the previous endpoint, and checks that the last lower endpoint is \(4\).
The function \texttt{initial} repeats the comparisons of Appendix~\ref{ap:initial}.
With the argument \texttt{tables} the script \texttt{wholeline.py} runs \texttt{initial} and \texttt{tables}, and with the argument \texttt{low} it runs the search on \([2,4]\).
The script \texttt{twoslope.py} runs the \(22\) bands in decreasing order, each preceded by \texttt{distortion} or \texttt{paired}, with the acceptance rule (C7), and checks the band joins.

```
