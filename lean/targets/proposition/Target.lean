import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

/-- `d × d` complex matrices, `M_d(ℂ)` in the source. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

open Classical in
/-- Hermitian functional calculus `f(A) = U diag(f(λ)) U*` for Hermitian `A`; used for
`A_i = √E_i` (source: Lüders channel) and the matrix logarithm in `D(ρ‖σ)`.
Junk value `0` on non-Hermitian input (never used). -/
noncomputable def hfun {n : Type} [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  if h : A.IsHermitian then h.cfc f else 0

open Classical in
/-- von Neumann entropy `S(ρ) = -tr(ρ log ρ)` with `0 log 0 = 0`, natural log
(source: "All logarithms are natural; S(ρ)=-tr(ρ log ρ) uses 0 log 0=0"). -/
noncomputable def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- Relative entropy `D(ρ‖σ) = tr ρ (log ρ - log σ)` (source, Section 2). Since
`Real.log 0 = 0`, `ρ log ρ` is computed correctly for singular `ρ`. -/
noncomputable def relEnt {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (trace (ρ * (hfun Real.log ρ - hfun Real.log σ))).re

/-- Lüders channel `𝓔(X) = ∑_i A_i X A_i`, `A_i = √E_i`. -/
noncomputable def luders {d m : ℕ} (E : Fin m → Mat d) (X : Mat d) : Mat d :=
  ∑ i, hfun Real.sqrt (E i) * X * hfun Real.sqrt (E i)

/-- `T = ∑_i (tr A_i)^2`, `A_i = √E_i` (tr A_i is real for Hermitian A_i). -/
noncomputable def Tsum {d m : ℕ} (E : Fin m → Mat d) : ℝ :=
  ∑ i, (trace (hfun Real.sqrt (E i))).re ^ 2

/-- `B_d = log(d+1) - 2 log 2/(d+1)`. -/
noncomputable def Bd (d : ℕ) : ℝ := Real.log ((d : ℝ) + 1) - 2 * Real.log 2 / ((d : ℝ) + 1)

/-- squared Euclidean norm of a vector of `ℂ^d`. -/
noncomputable def nsq {d : ℕ} (x : Fin d → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- the pure state `P = |ψ⟩⟨ψ|`, `ψ = x/‖x‖`. -/
noncomputable def pureProj {d : ℕ} (x : Fin d → ℂ) : Mat d :=
  ((nsq x)⁻¹ : ℂ) • vecMulVec x (star x)

/-- Euclidean unit ball of `ℂ^d ≅ ℝ^{2d}`. -/
def unitBall (d : ℕ) : Set (Fin d → ℂ) := {x | nsq x ≤ 1}

/-- `∫ f(P) dμ(P)` for the normalized unitarily invariant measure `μ` on pure states:
the radial projection of the uniform (Lebesgue) probability on the Euclidean unit ball of
`ℂ^d ≅ ℝ^{2d}` is the uniform measure on the unit sphere, whose image under
`ψ ↦ |ψ⟩⟨ψ|` is `μ`. -/
noncomputable def haarAvg (d : ℕ) (f : Mat d → ℝ) : ℝ :=
  (∫ x in unitBall d, f (pureProj x)) / (volume (unitBall d)).toReal

/-- `σ_P = (I + P)/(d+1)`. -/
noncomputable def sigmaP {d : ℕ} (P : Mat d) : Mat d := ((1 : ℂ) / ((d : ℂ) + 1)) • (1 + P)

/-- rank-one orthogonal projector. -/
def isRankOneProj {d : ℕ} (P : Mat d) : Prop := P.IsHermitian ∧ P * P = P ∧ P.rank = 1

/-- MIC: `d^2` positive semidefinite matrices, linearly independent over `ℂ`, summing to `I`. -/
def isMIC {d : ℕ} (E : Fin (d ^ 2) → Mat d) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ LinearIndependent ℂ E ∧ ∑ i, E i = 1

/-- SIC: `E_i = Π_i/d` with rank-one orthogonal projectors `Π_i` and
`tr(E_i E_j) = (d δ_ij + 1)/(d^2 (d+1))` (source eq. (sic)). -/
def isSIC {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (E : ι → Mat d) : Prop :=
  (∀ i, ∃ P : Mat d, isRankOneProj P ∧ E i = ((1 : ℂ) / (d : ℂ)) • P) ∧
  ∀ i j, trace (E i * E j) =
    ((d : ℂ) * (if i = j then 1 else 0) + 1) / ((d : ℂ) ^ 2 * ((d : ℂ) + 1))

/-- Theorem 1 (DeBrota–Stacey Conjecture 1): exact entropy-deficit identity, nonnegativity
of both terms, equality iff the MIC is a SIC, and the depolarizing form at equality. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ E : Fin (d ^ 2) → Mat d, isMIC E →
    (Bd d - haarAvg d (fun P => vnEntropy (luders E P))
        = haarAvg d (fun P => relEnt (luders E P) (sigmaP P))
          + (Tsum E - d) * Real.log 2 / ((d : ℝ) * ((d : ℝ) + 1))) ∧
    0 ≤ haarAvg d (fun P => relEnt (luders E P) (sigmaP P)) ∧
    0 ≤ (Tsum E - d) * Real.log 2 / ((d : ℝ) * ((d : ℝ) + 1)) ∧
    (haarAvg d (fun P => vnEntropy (luders E P)) = Bd d ↔ isSIC E) ∧
    (haarAvg d (fun P => vnEntropy (luders E P)) = Bd d →
      ∀ X : Mat d, luders E X = ((1 : ℂ) / ((d : ℂ) + 1)) • (X + trace X • (1 : Mat d)))
