module

public import GeneralizedStafford.Germs

@[expose] public section

/-!
# The two-call descent

Fix a right ideal `I` containing a regular element `s`. With `N = Kdim(R/I)`,
the induction assertion `P(e)` (`IdealBound I e`) asks that for all `x ∈ R`,
all `t ≠ 0`, and any regular-containing right ideal `J₀` with
`Kdim(R/J₀) ≤ e₀`, there is `H` such that `f = x + H t` drops both quotients:
`Kdim R/(I + fR) < e` and `Kdim R/(J₀ + fR) < e₀`.

* **Base `P(N+1)`** (`idealBound_initial`): one-step drop (`exists_affine_drop`)
  for `J₀`, while `R/(I + fR)` is a quotient of `R/I`.
* **Step `P(e+1) → P(e)`** (`idealBound_step`): the eight steps marked below.
  The first call gives `f = x + H t` and `J = I + fR`; a regular `b` with
  `f b ∈ I` exists by Goldie's theorem; the second call, for the same `I`, with
  offset `0`, tail `t b` and side ideal `(J, e)`, gives `g = H₂ t` with
  `Q = I + g b R` and `Kdim R/(Q + fR) < e`; pencil stability for `Q` and `J₀`
  supplies a nonzero central `λ`; the inclusion `g b λ = (f + λ g) b - f b`
  puts `Q ⊆ I + (f + λ g)R`, so the dimension drops, and
  `f + λ g = x + (H + λ H₂) t`.
* **Termination** (`idealBound_zero`): `N + 1` steps reach `P(0)`, i.e.
  `Kdim R/(I + fR) < 0`.
-/

namespace GeneralizedStafford

open Module MulOpposite nonZeroDivisors
open AlgebraicAnalysis AlgebraicAnalysis.Goldie AlgebraicAnalysis.DenominatorTorsion

universe u

variable {R : Type u} [Ring R]

/-- The induction assertion `P(e)`: for all `x`, all `t ≠ 0`, and any
regular-containing right ideal `J₀` with `Kdim(R/J₀) ≤ e₀`, there is `H` such
that `f = x + H t` satisfies `Kdim R/(I + fR) < e` and
`Kdim R/(J₀ + fR) < e₀`. -/
def IdealBound (I : Submodule Rᵐᵒᵖ R) (e : ℕ) : Prop :=
  ∀ (x t : R), t ≠ 0 →
    ∀ (J₀ : Submodule Rᵐᵒᵖ R) (e₀ : ℕ),
      (∃ s₀ ∈ J₀, s₀ ∈ R⁰) → Module.DevLE Rᵐᵒᵖ e₀ (R ⧸ J₀) →
      ∃ H : R,
        Module.Small Rᵐᵒᵖ e (R ⧸ (I ⊔ principalRightIdeal (x + H * t))) ∧
        Module.Small Rᵐᵒᵖ e₀ (R ⧸ (J₀ ⊔ principalRightIdeal (x + H * t)))

/-- **The pencil inclusion.** If `f b ∈ I` and `λ` is a central unit, then
`g b ∈ I + (f + λ g)R`, since `g b λ = (f + λ g) b - f b`. -/
theorem mul_mem_sup_pencil {I : Submodule Rᵐᵒᵖ R} {f g b lam : R}
    (hfb : f * b ∈ I) (hlam : ∀ x : R, lam * x = x * lam) (hu : IsUnit lam) :
    g * b ∈ I ⊔ principalRightIdeal (f + lam * g) := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : (f + ↑u * g) * b ∈ I ⊔ principalRightIdeal (f + ↑u * g) :=
    Submodule.mem_sup_right ⟨b, rfl⟩
  have h2 : g * b * ↑u = (f + ↑u * g) * b - f * b := by
    rw [add_mul, mul_assoc (↑u : R) g b, hlam (g * b)]; abel
  have h3 : g * b * ↑u ∈ I ⊔ principalRightIdeal (f + ↑u * g) := by
    rw [h2]; exact Submodule.sub_mem _ h1 (Submodule.mem_sup_left hfb)
  have h4 := Submodule.smul_mem _ (op (↑u⁻¹ : R)) h3
  have h5 : op (↑u⁻¹ : R) • (g * b * ↑u) = g * b := by
    change g * b * ↑u * ↑u⁻¹ = g * b
    rw [mul_assoc, Units.mul_inv, mul_one]
  rwa [h5] at h4

/-- The central correction stays in the affine coset:
`(x + H t) + λ (H₂ t) = x + (H + λ H₂) t` (Step 8 of the descent). -/
theorem affine_update (x H H₂ t lam : R) :
    (x + H * t) + lam * (H₂ * t) = x + (H + lam * H₂) * t := by
  simp only [add_mul, mul_assoc, add_assoc]

variable [IsSimpleRing R] [IsNoetherian Rᵐᵒᵖ R]
variable {k : Type*} [Field k] [Infinite k] [Algebra k R]

include k in
/-- **Base `P(N+1)`.** If `Kdim R/I ≤ N`, then `IdealBound I (N + 1)`:
one-step drop handles `J₀`, and `R/(I + fR)` is a quotient of `R/I`. -/
theorem idealBound_initial {I : Submodule Rᵐᵒᵖ R} {N : ℕ}
    (hfin : Module.DevLE Rᵐᵒᵖ N (R ⧸ I)) : IdealBound I (N + 1) := by
  intro x t ht J₀ e₀ hreg₀ hJ₀
  obtain ⟨H, hH⟩ := exists_affine_drop k hreg₀ hJ₀ x ht
  exact ⟨H, hfin.of_surjective (Submodule.factor le_sup_left)
    (Submodule.factor_surjective le_sup_left), hH⟩

include k in
/-- **The two-call step `P(e+1) → P(e)`** for a right ideal `I` containing a
regular element `s`: `IdealBound I (e + 1)` implies `IdealBound I e`.

The two hypotheses enter as follows. **Infinite centre** enters in Steps 5--7
only: Step 5 needs a nonzero central `λ` outside two finite exceptional sets;
Steps 6 and 7 use that `λ` is a central unit. **Finite deviation** enters only
in the termination `idealBound_zero`, where `Kdim R/I ≤ N` bounds the number
of steps. -/
theorem idealBound_step {I : Submodule Rᵐᵒᵖ R} {s : R} (hsI : s ∈ I) (hs : s ∈ R⁰)
    (e : ℕ) (hbound : IdealBound I (e + 1)) : IdealBound I e := by
  classical
  intro x t ht J₀ e₀ hreg₀ hJ₀
  -- Step 1 (first call): `f = x + H t` drops `J₀` and gives `Kdim R/J ≤ e`.
  obtain ⟨H, hJ, hdrop₀⟩ := hbound x t ht J₀ e₀ hreg₀ hJ₀
  set f := x + H * t with hf
  set J := I ⊔ principalRightIdeal f with hJdef
  -- Step 2 (torsion equation): a regular `b` with `f b ∈ I` (Goldie's theorem).
  obtain ⟨b, hb, hfb⟩ := exists_mul_mem_of_mem_nonZeroDivisors hsI hs f
  have htb : t * b ≠ 0 := fun h0 => ht (hb.2 t h0)
  -- Step 3 (second call, same `I`): offset `0`, tail `t b`, side ideal `(J, e)`.
  obtain ⟨H₂, hQ, htJ⟩ := hbound 0 (t * b) htb J e ⟨s, Submodule.mem_sup_left hsI, hs⟩ hJ
  set g := H₂ * t with hg
  have hgb : (0 : R) + H₂ * (t * b) = g * b := by rw [zero_add, hg, mul_assoc]
  rw [hgb] at hQ htJ
  set Q := I ⊔ principalRightIdeal (g * b) with hQdef
  -- Step 4 (joint quotient): `J + g b R = Q + f R`, so `Kdim R/(Q + fR) < e`.
  have hjoint : J ⊔ principalRightIdeal (g * b) = Q ⊔ principalRightIdeal f := by
    rw [hJdef, hQdef, sup_assoc, sup_assoc, sup_comm (principalRightIdeal f)]
  rw [hjoint] at htJ
  -- Step 5 (good central scalar): `λ ≠ 0` outside the two finite bad sets.
  have hbadQ := quotient_pencil_finite (k := k) hQ htJ g
  have hbad₀ := quotient_pencil_finite (k := k) hJ₀ hdrop₀ g
  obtain ⟨c, hc⟩ := ((hbadQ.union hbad₀).union (Set.finite_singleton (0 : k))).exists_notMem
  have hc0 : c ≠ 0 := fun h => hc (Set.mem_union_right _ h)
  set lam := algebraMap k R c with hlamdef
  have hlam : ∀ y : R, lam * y = y * lam := fun y => Algebra.commutes c y
  have hunit : IsUnit lam := (IsUnit.mk0 c hc0).map (algebraMap k R)
  have hsmallQ : Module.Small Rᵐᵒᵖ e (R ⧸ (Q ⊔ principalRightIdeal (f + lam * g))) := by
    by_contra hn
    exact hc (Set.mem_union_left _ (Set.mem_union_left _ hn))
  have hkeep₀ : Module.Small Rᵐᵒᵖ e₀ (R ⧸ (J₀ ⊔ principalRightIdeal (f + lam * g))) := by
    by_contra hn
    exact hc (Set.mem_union_left _ (Set.mem_union_right _ hn))
  -- Step 6 (pencil inclusion): `Q ⊆ I + (f + λ g)R`, so `Q + (f + λ g)R = I + (f + λ g)R`.
  have hideal : Q ⊔ principalRightIdeal (f + lam * g) =
      I ⊔ principalRightIdeal (f + lam * g) := by
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) le_sup_right
      rintro y ⟨r, rfl⟩
      exact Submodule.smul_mem _ (op r) (mul_mem_sup_pencil hfb hlam hunit)
    · exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
  -- Step 7 (drop): `Kdim R/(I + (f + λ g)R) = Kdim R/(Q + (f + λ g)R) < e`.
  rw [hideal] at hsmallQ
  -- Step 8 (affine form): `f + λ g = x + (H + λ H₂) t`.
  have heq : f + lam * g = x + (H + lam * H₂) * t := affine_update x H H₂ t lam
  rw [heq] at hsmallQ hkeep₀
  exact ⟨H + lam * H₂, hsmallQ, hkeep₀⟩

include k in
/-- **Termination.** If `I` contains a regular element and
`Kdim R/I ≤ N`, then `IdealBound I 0`: `N + 1` steps reach `P(0)`. -/
theorem idealBound_zero {I : Submodule Rᵐᵒᵖ R} (hreg : ∃ s ∈ I, s ∈ R⁰)
    {N : ℕ} (hfin : Module.DevLE Rᵐᵒᵖ N (R ⧸ I)) : IdealBound I 0 := by
  obtain ⟨s, hsI, hs⟩ := hreg
  have descend : ∀ h, IdealBound I h → IdealBound I 0 := fun h => by
    induction h with
    | zero => exact id
    | succ h ih => exact fun hb => ih (idealBound_step (k := k) hsI hs h hb)
  exact descend (N + 1) (idealBound_initial (k := k) hfin)

end GeneralizedStafford
