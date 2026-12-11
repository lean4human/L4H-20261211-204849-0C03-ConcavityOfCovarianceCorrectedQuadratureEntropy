# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hertz–Jabbour–Cerf conjecture on concavity of covariance-corrected quadrature entropy

## Original statement

    Fix any $\hbar>0$ and consider a single bosonic mode with canonical position and momentum quadratures $\hat x$ and $\hat p$, with $[\hat x,\hat p]=i\hbar I$. For a density operator $\rho$ on $L^2(\mathbb R)$, let $W_{\rho,x}$ and $W_{\rho,p}$ be the position and momentum probability densities, equivalently the two marginals of the state's Wigner function. Define
    $$
    h(f)=-\int_{\mathbb R} f(t)\ln f(t)\,dt,
    \qquad
    F(\rho)=h(W_{\rho,x})+h(W_{\rho,p})
      -\frac12\ln\!\left(\frac{\sigma_x^2(\rho)\,\sigma_p^2(\rho)}{\det\gamma(\rho)}\right).
    $$
    Here $\gamma(\rho)$ is the central covariance matrix. Its diagonal entries $\sigma_x^2(\rho)$ and $\sigma_p^2(\rho)$ are the two variances. Its off-diagonal entry is the symmetrized covariance
    $$
    \sigma_{xp}(\rho)=\tfrac12\langle\hat x\hat p+\hat p\hat x\rangle_\rho
      -\langle\hat x\rangle_\rho\langle\hat p\rangle_\rho,
    \qquad
    \det\gamma(\rho)=\sigma_x^2(\rho)\,\sigma_p^2(\rho)-\sigma_{xp}(\rho)^2 .
    $$
    The symmetrized second moment is read in the quadratic-form sense when only the two quadrature second moments are known to be finite.
    
    Is $F$ concave on its domain? That is, for every pair of one-mode states $\rho_1,\rho_2$ and every $\lambda\in[0,1]$ for which all three functional values are defined, does
    $$
    F\bigl(\lambda\rho_1+(1-\lambda)\rho_2\bigr)\ge
      \lambda F(\rho_1)+(1-\lambda)F(\rho_2)
    $$
    hold?

## Source or original work

    Anaelle Hertz, Michael G. Jabbour and Nicolas J. Cerf, Entropy-power uncertainty relations: towards a tight inequality for all Gaussian pure states, Journal of Physics A: Mathematical and Theoretical, volume 50, article 385301, 2017. Section Three, subsection C, Equation Thirty-Three on page six and the discussion following Equation Fifty-Two on page eight. Appendix A, subsection Three, pages eleven to thirteen.

## Definitions and assumptions

    Each state is a positive trace-class operator of trace one. The states and their indicated mixture have finite quadrature second moments and integrable marginal entropy integrands $W_{\rho,x}\ln W_{\rho,x}$ and $W_{\rho,p}\ln W_{\rho,p}$, with $0\ln 0=0$. The covariance determinant is positive by the Schrödinger–Robertson inequality. Means and covariances may differ, and the Wigner function may take negative values.
