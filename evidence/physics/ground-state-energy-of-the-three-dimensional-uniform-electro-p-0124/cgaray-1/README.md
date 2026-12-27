# A lower bound for the ground-state energy of the uniform electron gas at r_s = 1

**Claim.** The ground-state energy per electron of the unpolarised uniform electron gas at $`r_s=1`$ in the thermodynamic limit (Hartree) satisfies

```math
0.5020\;\le\;\varepsilon\;\le\;0.64679 .
```

The new part is the lower end. The elementary value is 0.2049. The best lower ends we found among the open submissions on 25 December 2026 are 0.50111 (jjoshua2, pull request 352629) and 0.50095 (detochenko, pull request 350635), so the improvement is about 0.0009. The upper end is only the Hartree-Fock energy of plane waves; pull request 350635 claims a better one (0.61619), which is not used or checked here. This is not a solution of the problem, which asks for the width 1e-4. The accepted numerical value is near 0.587.

**What is taken from others.** The method of section 2 is that of pull request 350635 in its version of 24 December (head 25323ff): bound each density wave below by its commutator with a particle-hole operator, estimate the price by one-body operators with the same function $`f`$ in both terms and several values of $`i`$, fill the resulting levels. The form of the certificate and the curvature argument of 4.2 also come from there. Splitting $`1/r`$ with a mixture of charged balls instead of a Gaussian inside this method was done first in pull request 352629, which kept the functions of 350635 up to a common scale and gained 0.00016.

**What is new.** All functions of the certificate, the radii and the weights of the balls were optimised together, from a random starting point, on a grid that is finer near $`k_F`$ and reaches further ($`T=27`$). `run.py` is a new program with its own certificate; no code or data of the other pull requests is used. It needs NumPy only and one core, and runs in about 25 seconds with 0.7 GB.

## 1. Setting

$`\Lambda=(\mathbb R/L\mathbb Z)^3`$, $`V=L^3`$, $`\Lambda^*=(2\pi/L)\mathbb Z^3`$, $`n=N/V=3/(4\pi)`$, $`k_F=(3\pi^2n)^{1/3}=(9\pi/4)^{1/3}`$, $`\hat v(q)=4\pi/q^2`$, $`\int_qF=\int_{\mathbb R^3}F(q)\,d^3q/(2\pi)^3`$. The periodic Coulomb potential with mean value zero is $`\varphi(x)=V^{-1}\sum_{0\ne q\in\Lambda^*}\hat v(q)e^{iq\cdot x}`$, and

```math
H_N=-\tfrac12\sum_j\Delta_j+\sum_{i\lt j}\varphi(x_i-x_j)+\tfrac12N\xi_L,\qquad \xi_L=\lim_{x\to0}\big(\varphi(x)-|x|^{-1}\big)=\xi_1/L .
```

The last term vanishes in the limit. $`o(1)`$ tends to 0 as $`L\to\infty`$ at fixed $`n`$. The lower bound holds for every $`N`$ and every spin polarisation.

## 2. Lower bound

### 2.1 Theorem

The data are

* radii $`R_k>0`$ and weights $`p_k>0`$ with $`\sum p_k=1`$; with $`\phi_0(x)=3(\sin x-x\cos x)/x^3`$ let $`\phi(q)=\sum_kp_k\phi_0(qR_k)`$;
* a number $`\mu`$, a function $`\beta(q)\in[0,1)`$ of $`q=|q|`$ with bounded support and a real vector $`c(q)`$ with components $`c_i(q)`$ and $`\sum_ic_i(q)^2\le1`$, both piecewise constant;
* a piecewise linear function $`\psi(q)`$ (jumps are allowed) with $`|\psi(q)|\le\sqrt{8\pi\beta(1-\beta)}\,|\phi(q)|`$; let $`\psi_i=c_i\psi`$ and $`\psi_{il}=q\beta c_ic_l`$;
* for finitely many pairs $`(i,\alpha)`$ continuous piecewise linear functions $`f_{i\alpha},g_{i\alpha},h_{i\alpha}:[0,T]\to\mathbb R`$ of any sign, extended by 0, with

```math
2\sum_\alpha\int_kf_{i\alpha}(|k|)^2\le1\quad\text{for every }i .\qquad(2.1)
```

Let $`\Phi_i(x)=\int_0^x\psi_i`$, $`\Phi_{il}(x)=\int_0^x\psi_{il}`$, $`\Delta(s,t)=\Phi(s+t)-\Phi(|s-t|)`$ with the same indices, $`C_g=\sum g_{i\alpha}^2`$, $`C_h=\sum h_{i\alpha}^2`$, and

```math
\kappa_i(s,t)=\sum_\alpha\big(f_{i\alpha}(s)g_{i\alpha}(t)+h_{i\alpha}(s)f_{i\alpha}(t)\big),\qquad
K(s,t)=\sum_i\kappa_i\Delta_i-\sum_{i,l}\kappa_i\kappa_l\Delta_{il}.
```

Define

```math
u=\frac12\sum_{k,l}p_kp_l\Big(\frac3{2R_>}-\frac{3R_<^2}{10R_>^3}\Big),\qquad D=\sum_kp_k\frac{3R_k^2}{10},
```

with $`R_>,R_<`$ the larger and the smaller of $`R_k,R_l`$, and

```math
I(s)=\int_0^Tt\,\big(K(s,t)-K(t,s)\big)dt,\qquad
\lambda(s)=\frac{s^2}2-u-C_g(s)+C_h(s)+\frac{I(s)}{4\pi^2s} .\qquad(2.2)
```

**Theorem.** If $`T^2/2-u>\mu`$, then

```math
\varepsilon\;\ge\;\mu-\frac2n\int_k\Big[(\mu-\lambda(|k|))_++C_h(|k|)\Big]-D .
```

### 2.2 Splitting with balls

Let $`\rho_R`$ be the uniform probability density on the ball of radius $`R`$, $`\eta=\sum_kp_k\rho_{R_k}`$ and $`m=\eta*\eta`$, a radial probability density with bounded support. Put $`v_1=m*|x|^{-1}`$ and $`v_2=|x|^{-1}-v_1`$. By Newton's theorem $`v_1(x)=\int m(y)\max(|x|,|y|)^{-1}dy`$, so $`v_2\ge0`$, and $`v_2`$ has bounded support. Further

* $`\hat v_1(q)=\hat v(q)\phi(q)^2`$, because $`\phi_0(qR)`$ is the Fourier transform of $`\rho_R`$;
* $`v_1(0)=\iint\eta(x)\eta(y)|x-y|^{-1}=2u`$: the potential of $`\rho_{R_>}`$ inside its ball is $`\frac3{2R_>}-\frac{r^2}{2R_>^3}`$, and the mean of $`r^2`$ over the ball of radius $`R_<`$ is $`\frac35R_<^2`$;
* $`\int v_2=\frac{2\pi}3\int|y|^2m(y)dy=\frac{2\pi}3\cdot2\sum_kp_k\frac35R_k^2`$ (integrate $`|x|^{-1}-\max(|x|,|y|)^{-1}`$ over $`x`$), so $`\frac n2\int v_2=D`$.

On the torus $`\varphi=\varphi_1+\varphi_2`$ with $`\varphi_1=V^{-1}\sum_{q\ne0}\hat v_1(q)e^{iq\cdot x}`$ and $`\varphi_2(x)=\sum_{l\in\mathbb Z^3}v_2(x+Ll)-V^{-1}\int v_2\ge-V^{-1}\int v_2`$. With $`b_q=\sum_je^{iq\cdot x_j}`$, and because $`V^{-1}\sum_{q\ne0}\hat v_1(q)=v_1(0)+o(1)`$,

```math
H_N\ge-\tfrac12\sum_j\Delta_j+\frac1{2V}\sum_{q\ne0}\hat v_1(q)\,b_q^\dagger b_q-N\big(u+D+o(1)\big).\qquad(2.3)
```

### 2.3 One density wave

Let $`a_{k\sigma}`$ be the fermion operators, $`n_{k\sigma}=a^\dagger_{k\sigma}a_{k\sigma}`$ and $`b_q=\sum a^\dagger_{k+q,\sigma}a_{k\sigma}`$. For $`q\ne0`$ let $`\kappa_q=\sum_ic_i(|q|)\kappa_i`$ and $`A_q=\sum_{k\sigma}\kappa_q(|k|,|k+q|)a^\dagger_{k+q,\sigma}a_{k\sigma}`$ (a finite sum). Then

```math
[b_q^\dagger,A_q]=\sum_{k\sigma}\kappa_q(|k|,|k+q|)(n_{k\sigma}-n_{k+q,\sigma}),\qquad
[A_q^\dagger,A_q]=\sum_{k\sigma}\kappa_q(|k|,|k+q|)^2(n_{k\sigma}-n_{k+q,\sigma}).\qquad(2.4)
```

Take a normalised $`\Psi`$ and let $`M,B`$ be the expectation values of these two operators, $`X=\|b_q\Psi\|=\|b_q^\dagger\Psi\|`$ and $`\alpha=\|A_q^\dagger\Psi\|^2`$. Then $`\|A_q\Psi\|^2=\alpha+B`$ and

```math
|M|=|\langle b_q\Psi,A_q\Psi\rangle-\langle A_q^\dagger\Psi,b_q^\dagger\Psi\rangle|\le X\big(\sqrt{\alpha+B}+\sqrt\alpha\big),\qquad
\big(\sqrt{\alpha+B}+\sqrt\alpha\big)^2\le\frac{\beta(\alpha+B)+(1-\beta)\alpha}{\beta(1-\beta)} .
```

For $`w(q)=\psi(q)/q`$, which may have either sign, we have $`w^2\le2\hat v_1\beta(1-\beta)`$. The numerator on the right is $`\alpha+\beta B\ge0`$. Therefore, from $`wM\le|w||M|\le\frac12\hat v_1X^2+\frac{w^2}{2\hat v_1}(\sqrt{\alpha+B}+\sqrt\alpha)^2`$,

```math
\tfrac12\hat v_1(q)\|b_q\Psi\|^2\ge w(q)M-\beta(q)B-\alpha .\qquad(2.5)
```

If $`\beta(q)=0`$ or $`\hat v_1(q)=0`$, then $`w(q)=0`$, and (2.5) holds because its left-hand side is $`\ge0`$ and $`\alpha+\beta B\ge0`$.

### 2.4 The sum of the prices

Assume first that (2.1) holds for the lattice, that is, with $`V^{-1}\sum_k`$ in place of $`\int_k`$. Then

```math
\frac1V\sum_{0\ne q\in\Lambda^*}\|A_q^\dagger\Psi\|^2\le\sum_{k\sigma}\Big[C_g(|k|)\langle n_{k\sigma}\rangle+C_h(|k|)\big(1-\langle n_{k\sigma}\rangle\big)\Big].\qquad(2.6)
```

*Proof.* Let $`A_{q,i}`$ be $`A_q`$ with $`\kappa_i`$ in place of $`\kappa_q`$. As $`A_q=\sum_ic_iA_{q,i}`$ and $`\sum c_i^2\le1`$, $`\|A_q^\dagger\Psi\|^2\le\sum_i\|A_{q,i}^\dagger\Psi\|^2`$. So it is enough to treat one $`i`$, with only the functions of this $`i`$ on the right; we omit the index. Let $`F_{\alpha\sigma}(x)=V^{-1/2}\sum_kf_\alpha(|k|)e^{ik\cdot x}a_{k\sigma}`$ and define $`G,H`$ with $`g,h`$ in the same way. Then $`A_q^\dagger=\int_\Lambda e^{-iq\cdot x}\sum_{\alpha\sigma}(F^\dagger_{\alpha\sigma}G_{\alpha\sigma}+H^\dagger_{\alpha\sigma}F_{\alpha\sigma})dx`$. The anticommutator of $`H^\dagger_{\alpha\sigma}(x)`$ and $`F_{\alpha\sigma}(x)`$ is a number that does not depend on $`x`$, so it contributes only for $`q=0`$. Hence for $`q\ne0`$ we may replace the integrand by $`Z=\sum_{\alpha\sigma}(F^\dagger_{\alpha\sigma}G_{\alpha\sigma}-F_{\alpha\sigma}H^\dagger_{\alpha\sigma})`$. By Parseval's identity the left-hand side of (2.6) is at most $`\int_\Lambda\|Z(x)\Psi\|^2dx`$, and by $`\|\sum_jX_j\chi_j\|^2\le\|\sum_jX_jX_j^\dagger\|\sum_j\|\chi_j\|^2`$

```math
\|Z\Psi\|^2\le\Big\|\sum_{\alpha\sigma}\big(F^\dagger_{\alpha\sigma}F_{\alpha\sigma}+F_{\alpha\sigma}F^\dagger_{\alpha\sigma}\big)\Big\|\sum_{\alpha\sigma}\big(\|G_{\alpha\sigma}\Psi\|^2+\|H^\dagger_{\alpha\sigma}\Psi\|^2\big).
```

The operator in the norm is the number $`2V^{-1}\sum_\alpha\sum_kf_\alpha^2\le1`$. Finally $`\int\|G_{\alpha\sigma}\Psi\|^2dx=\sum_kg_\alpha^2\langle n_{k\sigma}\rangle`$ and $`\int\|H^\dagger_{\alpha\sigma}\Psi\|^2dx=\sum_kh_\alpha^2(1-\langle n_{k\sigma}\rangle)`$. ∎

### 2.5 End of the proof

Divide (2.5) by $`V`$, sum over $`q\ne0`$ and insert (2.4) and (2.6) into (2.3). The expectation value of $`H_N`$ is at least

```math
\sum_{k\sigma}\lambda_L(k)\langle n_{k\sigma}\rangle-\sum_{k\sigma}C_h(|k|)-N(D+o(1)),
```

```math
\lambda_L(k)=\frac{k^2}2-u-C_g+C_h+\frac1V\sum_{q\ne0}\Big[(w\kappa_q-\beta\kappa_q^2)(|k|,|k+q|)-(w\kappa_q-\beta\kappa_q^2)(|k-q|,|k|)\Big]
```

($`u`$ was moved into $`\lambda_L`$ with $`\sum\langle n_{k\sigma}\rangle=N`$). The summands are bounded by $`C/|q|`$, have bounded support and are, apart from finitely many spheres, Lipschitz continuous with constant $`C/|q|^2`$; at most $`CL^2`$ lattice cells meet the spheres. So the sums converge to the integrals with an error $`O(1/L)`$, uniformly in $`k`$. With $`s=|k|`$, $`t=|k\pm q|`$, $`d^3q=2\pi t^2dt\,d\zeta`$ and $`q\,dq=st\,d\zeta`$ ($`\zeta`$ the cosine of the angle, up to the sign),

```math
\int_qw\,c_i\kappa_i(|k|,|k+q|)=\frac1{4\pi^2s}\int t\,\kappa_i(s,t)\Delta_idt,\qquad
\int_q\beta\,c_ic_l(\kappa_i\kappa_l)(|k|,|k+q|)=\frac1{4\pi^2s}\int t\,\kappa_i(s,t)\kappa_l(s,t)\Delta_{il}dt,
```

and likewise with $`\kappa(t,s)`$ for the second function. Hence $`\lambda_L(k)=\lambda(|k|)+O(1/L)`$ for $`|k|\le T`$, and $`\lambda_L(k)=k^2/2-u>\mu`$ for $`|k|>T`$. From $`0\le\langle n_{k\sigma}\rangle\le1`$ and $`\sum\langle n_{k\sigma}\rangle=N`$ we get $`\sum\lambda_L\langle n_{k\sigma}\rangle\ge\mu N-\sum_{k\sigma}(\mu-\lambda_L(k))_+`$. Divide by $`N`$ and let $`L\to\infty`$. The sums in the lattice version of (2.1) are Riemann sums, so it holds after multiplying all $`f_{i\alpha}`$ by a factor $`1+o(1)`$, which changes $`\lambda_L`$ by $`o(1)`$ uniformly. ∎

## 3. Upper bound

The Slater determinant of plane waves in a closed shell for both spins has in the limit the energy $`\frac3{10}k_F^2-\frac3{4\pi}k_F`$ per electron (kinetic plus exchange energy; the direct term cancels the background). `hartree_fock_below` checks in rational arithmetic that this is below 0.64679, with $`k_F`$ enclosed between two rational numbers whose cubes enclose $`9\pi/4`$. (The value is 0.646785.)

## 4. Numerical evaluation

### 4.1 Exact quadrature

All edges (of the shells on which $`f,g,h`$ are linear, and of the cells on which $`\beta`$ and $`c`$ are constant) are multiples of $`d`$. The values of $`\beta`$ and $`c`$ on the cells are interpolated from a shorter table and $`c`$ is normalised; the theorem holds for any values. On every interval $`[jd,(j+1)d]`$ the program takes for $`\psi`$ the linear interpolation of $`\sqrt{8\pi\beta(1-\beta)}\,\mathrm{sign}(\phi(q_j))(|\phi(q_j)|-\epsilon)`$, $`\epsilon=d^2\max R_k^2/40+10^{-12}`$. Since $`\phi_0`$ is the Fourier transform of the uniform density on the unit ball, $`|\phi_0''|\le\int x_1^2=\frac15`$. So the linear interpolation of $`\phi`$ differs from $`\phi`$ by at most $`\frac{d^2}8\cdot\frac15\max R_k^2`$. On intervals where $`\phi`$ has the same sign at both ends and $`|\phi|>\epsilon`$ there, this gives $`|\psi|\le\sqrt{8\pi\beta(1-\beta)}\,|\phi|`$. On all other intervals $`\psi`$ is set to 0. The sine and cosine are only used for $`x\ge1`$; for $`x<1`$ the Taylor series with 12 terms has an error far below $`10^{-12}`$.

Now $`\psi_i,\psi_{il}`$ are linear on the intervals and their integrals quadratic. For a node $`s=jd`$ the functions $`t\kappa_i\Delta_i`$ and $`t\kappa_i\kappa_l\Delta_{il}`$ are polynomials in $`t`$ of degree at most 4 and 5 on each interval, because $`s+t`$ and $`|s-t|`$ stay in one interval. The three-point Gauss rule integrates them exactly. It is also exact for $`\int C_h`$ and for the integrals in (2.1) on the shells (degree 4). For every $`i`$ the functions $`f_{i\alpha}`$ are divided by one factor so that (2.1) holds.

### 4.2 Between the nodes

Let $`Y(s)=s(\mu-\lambda(s))`$ on one shell, and write $`I=I_1-I_2`$ with $`K(s,t)`$ in $`I_1`$ and $`K(t,s)`$ in $`I_2`$. Let $`k_i`$ be $`\kappa_i(s,t)`$ in $`I_1`$ and $`\kappa_i(t,s)`$ in $`I_2`$; it is linear in $`s`$ on the shell, and $`k_i'=\partial_sk_i`$. For an index $`\nu`$ ($`i`$ or $`il`$) let $`m_\nu`$ be the maximum of $`|\psi_\nu|`$, $`V_\nu`$ its total variation on $`[0,\infty)`$ and $`P_\nu=\int|\psi_\nu|`$. The derivative of $`\Delta_\nu`$ in $`s`$ jumps at $`s=t`$ by $`-2\psi_\nu(0)`$. For $`\nu=il`$ this is 0. For $`\nu=i`$ it contributes $`-2s\psi_i(0)k_i(s,s)`$ to both $`I_1''`$ and $`I_2''`$, which cancels because $`\kappa_i(s,t)`$ and $`\kappa_i(t,s)`$ agree at $`t=s`$. So $`I'`$ is Lipschitz continuous on the shell and almost everywhere $`|I''|\le J_1+J_2`$, both of the form

```math
\sum_i\Big[4m_i\!\int\!t|k_i'|dt+2V_i\sup_t(t|k_i|)\Big]+\sum_{i,l}\Big[2P_{il}\!\int\!t|k_i'k_l'|dt+4m_{il}\!\int\!t\big(|k_ik_l'|+|k_i'k_l|\big)dt+2V_{il}\sup_t(t|k_ik_l|)\Big].
```

This follows from $`|\Delta_\nu|\le P_\nu`$, $`|\partial_s\Delta_\nu|\le2m_\nu`$ and $`\int|\psi_\nu(x+\delta)-\psi_\nu(x)|dx\le V_\nu|\delta|`$; the points $`s+t`$ and $`|s-t|`$, $`t\ge0`$, together cover $`[0,\infty)`$ twice, which gives the factor 2 at $`V_\nu`$. With $`(sC_g)''\ge-4\sum|gg'|`$ and $`(sC_h)''\le4\sum|hh'|+2s\sum h'^2`$ we get $`Y''\ge-M`$ with

```math
M=3s_{\max}+\frac{\sup(J_1+J_2)}{4\pi^2}+4\max\sum|gg'|+4\max\sum|hh'|+2s_{\max}\sum h'^2 .
```

On a pair of shells $`k_i`$ is linear in $`s`$ and in $`t`$. So $`|k_i|`$ is at most the linear interpolation in $`t`$ of the larger one of its values at the two ends of the shell of $`s`$, and $`|k_i'|`$ at most the linear interpolation in $`t`$ of its values; the integrals of these majorants are exact. As $`Y+Ms^2/2`$ is convex, $`Y`$ is at most the linear interpolation of its values at two neighbouring nodes of distance $`\delta`$, plus $`M\delta^2/8`$. The program adds $`M\delta^2/8`$ to the nodal values, takes positive parts and integrates $`\int_k(\mu-\lambda)_+=\frac1{2\pi^2}\int sY_+ds`$ exactly for the linear interpolation. ($`\delta=d`$ for shells below $`s=2.4`$, at most $`2d`$ up to 5 and $`4d`$ beyond.)

### 4.3 Rounding

Everything is computed in double precision (unit roundoff $`u_0=2^{-53}\approx1.1\cdot10^{-16}`$). Every term takes part in fewer than $`10^5`$ successive additions, so the rounding error of a sum is less than $`2\cdot10^{-11}`$ times the sum of the absolute values of its terms, also with the few operations that make up a term. The program widens every sum in the unfavourable direction by $`10^{-9}`$ times this sum or a larger number (`EPS`). In $`I(s)`$ the $`\Delta_\nu`$ and $`\kappa_i`$ can be small compared with their terms; there $`2P_\nu`$ and $`\sum(|fg|+|hf|)`$ are used instead. The same allowance covers the rounding of $`\sum c_i^2=1`$. The values of the certificate need no accuracy at all, since the theorem holds for every choice.

## 5. Values and checks

With balls of radii 0.341465, 0.399887, 0.458426 (weights 0.215467, 0.355520, 0.429013), $`\mu=1.162887`$, three values of $`i`$, three of $`\alpha`$, 115 shells, $`T=27`$ and $`d=0.0025`$:

| term | value |
|---|---|
| $`\mu`$ | 1.162887 |
| $`-(2/n)\int_k(\mu-\lambda)_+`$ | -0.000633 |
| $`-(2/n)\int_kC_h`$ | -0.608603 |
| $`-D`$ | -0.051640 |
| lower bound | 0.502011 |

The following tests are not part of the proof.

* (2.6) was tested as an operator inequality by exact diagonalisation in a Fock space of 256 dimensions (four momenta, two spins) with 60 sets of random data of both signs, one to three values of $`i`$ and of $`\alpha`$, and random unit vectors $`c(q)`$. No violation was found. With 0.3 times the right-hand side it is violated in some cases.
* $`\lambda(s)`$ was computed at 12 points between 0.3 and 6 by a separate program that integrates directly over the length and the angle of $`q`$, without $`\Phi_\nu`$ and with the exact $`\phi`$. The nodal values of $`Y(s)`$ in `run.py`, which should be upper bounds, were above the direct values at all points, by 1e-7 to 4e-7. (2.1) was computed there on another grid.
* $`u`$ and $`D`$ agree with a Monte Carlo average over pairs of points in the balls (1.4490 with standard error 0.0005 against 1.44957; 0.05166 against 0.05164).

Where the gap comes from: the accepted value is near 0.587. Dropping $`v_2`$ costs up to 0.052, and the rest is lost mainly in (2.6), as pull request 350635 also notes. Further tuning of the certificate seems to give little: the last changes of the grid moved the optimum by less than 0.0001.

## 6. Sources and tools

Pull request 350635 (detochenko) for the method and pull request 352629 (jjoshua2) for the ball mixture within it, as described at the top. E. H. Lieb and H. Narnhofer, J. Stat. Phys. 12, 291 (1975) for the splitting with charged balls and the elementary bound. The certificate was found by numerical optimisation (gradient descent and L-BFGS with JAX); the search is not needed for the proof. Prepared with Claude Code (model claude-opus-5-6).
