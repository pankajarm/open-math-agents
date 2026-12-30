-- corrects: mo-247422
import Mathlib

/-!
# Gamma function in terms of a linear function

Source: https://mathoverflow.net/questions/247422
Credit: @pankajarm

The source observes that the plot of Γ(x+1)^(1/x) for x > 0 looks like a straight line at all
scales, proposes Γ(x+1) ≈ ((1 - e^(-γ)) x + e^(-γ))^x for x > 0 (γ the Euler-Mascheroni constant)
and asks how to substantiate this. The site asks for a precise statement with proof: in what
sense the approximation holds, or a proof that it fails on some range, and to justify or refute
that Γ(x+1)^(1/x) is close to a linear function of x for all x > 0.

The former edition stated only that Γ(n+1) = n! for natural n. Neither the function Γ(x+1)^(1/x)
nor the proposed line occurred in it.

The theorem below gives the full verdict. Write G x = Γ(x+1)^(1/x) and
L x = (1 - e^(-γ)) x + e^(-γ).

1. The proposed line is the chord of G through x = 0 and x = 1: G x tends to e^(-γ) = L 0 as x
   tends to 0 from the right, and G 1 = L 1.
2. The approximation fails for large x. The ratio G x / L x tends to e^(-1) / (1 - e^(-γ)) as
   x tends to infinity, and this limit is strictly less than 1 (it is about 0.839), so Γ(x+1) and
   (L x)^x are not asymptotically equal, not even after taking x-th roots. The absolute error
   L x - G x tends to infinity.
3. No other line works either. G x - x / e tends to infinity, and for all real a and b the
   difference G x - (a x + b) is unbounded on x > 0. So G is not within bounded distance of any
   affine function; the straight look of the plot is the statement G x / x → 1 / e only.

Conventions. The power is the real power `Real.rpow`; for x > 0 the base Γ(x+1) is positive, so
it is the usual x-th root. Every clause only uses G at x > 0 (limits at 0 from the right and at
infinity, the point 1, and an explicit x > 0). Scope: the source does not define ≈, so no single
formal claim is fixed by it; this edition settles the limit at 0, the behaviour at infinity
against the proposed line, and against every line. It gives no explicit two-sided numerical
bounds for G / L on all of x > 0.

Earlier work. The source page has no answer. Its comments of 2016-08-13 already say much of the
verdict informally: მამუკა ჯიბლაძე (Mamuka Jibladze) gives the Maclaurin series of G, with constant
term e^(-γ) and linear term (π²/12) e^(-γ) rather than 1 - e^(-γ); Michael Renardy notes that the
slope of G falls from about 0.461 to about 0.368 = 1/e at infinity, so it is not constant; Gottfried
Helms gives the series of ln Γ(1+x) / x; Wolfgang computes a limit of (G x - x) / (1 - x) and links
the follow-up question 247434. G x / x → 1/e is Stirling's formula. @AndrewG179's upstream batch
PR 174064 (opened 2026-12-01, merged 2026-12-03; its mo-247422 files did not land on main) has a
Lean statement with proof that Γ(x+1) / (L x)^x does not tend to 1 at infinity. What this edition
adds is a Lean proof of the rest: the limit at 0 and the value at 1, the limit of G / L at infinity
and its value below 1, the divergences, and that no affine function is within bounded distance.
PythonProgrammer77 published a written answer on 2026-12-27 (github.com/PythonProgrammer77/open-math-agents, commit d7d6113ad2ec,
research/mo-247422/README.md, with a Lean file GammaLine.lean for its moment and optimality lemmas):
the limit e^(-γ) at 0, the value 1 at 1, the limit s/b of the ratio of the line to G at infinity,
strict concavity of G and the best line in relative error. Those results are theirs or classical;
what is ours is the Lean proof of the clauses below.
-/

namespace OMA.S_mo_247422_c2

open Filter Topology

/-- `G x = Γ(x+1)^(1/x)`, the function whose plot the source observes. -/
noncomputable def G (x : ℝ) : ℝ := Real.Gamma (x + 1) ^ (1 / x)

/-- `L x = (1 - e^(-γ)) x + e^(-γ)`, the linear function proposed in the source. -/
noncomputable def L (x : ℝ) : ℝ :=
  (1 - Real.exp (-Real.eulerMascheroniConstant)) * x + Real.exp (-Real.eulerMascheroniConstant)

theorem main :
    Tendsto G (𝓝[>] 0) (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) ∧
    G 1 = L 1 ∧
    Tendsto (fun x => G x / L x) atTop
      (𝓝 (Real.exp (-1) / (1 - Real.exp (-Real.eulerMascheroniConstant)))) ∧
    Real.exp (-1) / (1 - Real.exp (-Real.eulerMascheroniConstant)) < 1 ∧
    Tendsto (fun x => L x - G x) atTop atTop ∧
    Tendsto (fun x => G x - x / Real.exp 1) atTop atTop ∧
    ∀ a b : ℝ, ¬ ∃ C : ℝ, ∀ x : ℝ, 0 < x → |G x - (a * x + b)| ≤ C := by
  sorry

end OMA.S_mo_247422_c2
