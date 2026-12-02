module

public import GeneralizedStafford.Basic
public import AlgebraicAnalysis.Module.DualSeparationGeneral
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

/-!
# Germs, pencil stability and one-step dimension drop

The Gabriel quotient `F_e` and its germs are represented concretely by the
germ calculus of `AlgebraicAnalysis.Module.Germ`: a germ of level `e` of a
module `X` is an element of `Section R e X = Hom Rᵐᵒᵖ e R X`, i.e. a partial
map from a submodule of `R` with small cokernel, modulo maps that agree on a
dense submodule; `Hom.Epic w` is "`w` is epic modulo `Kdim < e`".

* **Central scalars.** A central `λ ∈ k` acts on sections of a critical
  module through the centre of its Schur division ring
  (`section_central_scalar`).
* **Unit germs.** `q_J r` is epic iff `Kdim R/(J + rR) < e`
  (`smul_mkQ_epic_iff`).
* **Pencil stability.** An epic germ `v` stays epic along `v + u λ` for all
  but finitely many central `λ` (`germ_pencil_finite`), so `Kdim R/(J + fR) < e`
  persists along `f + λ g` for almost all `λ` (`quotient_pencil_finite`).
* **One-step drop.** Escape and maximal rank from `AlgebraicAnalysis`
  combine with central pencils (`exists_affine_direction_of_goldie`,
  `exists_affine_source_of_goldie`) to give, for any regular-containing right
  ideal `J` with `Kdim R/J ≤ e`, any `x` and any `t ≠ 0`, some `H` with
  `Kdim R/(J + (x + H t)R) < e` (`exists_affine_drop`).
-/

namespace GeneralizedStafford

open Module Module.Germ MulOpposite nonZeroDivisors
open AlgebraicAnalysis AlgebraicAnalysis.Goldie AlgebraicAnalysis.TorsionEscape
open AlgebraicAnalysis.DenominatorTorsion

universe u v

/-! ## Central scalars -/

section CentralScalars

variable {R : Type u} [Ring R] {C : Type v} [AddCommGroup C] [Module Rᵐᵒᵖ C] {e : ℕ}

/-- A central field `k` of `R`, viewed in the centre of `Rᵐᵒᵖ`. -/
def oppositeCentralField (k : Type*) [Field k] [Algebra k R] : k →+* Subring.center Rᵐᵒᵖ :=
  (algebraMap k Rᵐᵒᵖ).codRestrict _ (fun c =>
    Subring.mem_center_iff.mpr fun r => (Algebra.commutes c r).symm)

/-- Right multiplication of a section by a central scalar `λ` is the left
action of the Schur endomorphism `φ_λ`, also for germs defined only on a dense submodule. -/
theorem section_central_scalar (a : Subring.center Rᵐᵒᵖ) (w : Section R e C) :
    a.val • w = End.centralMap (R := Rᵐᵒᵖ) (e := e) (C := C) a • w := by
  have he : Hom.reducedMap (e := e) (End.centralScalar (C := C) a) =
      End.centralScalar (C := C ⧸ smallRadical Rᵐᵒᵖ e C) a := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (smallRadical Rᵐᵒᵖ e C) x
    rfl
  have hs : Hom.reducedMap (e := e) (Section.leftMul (unop a.val)) =
      End.centralScalar (C := R ⧸ smallRadical Rᵐᵒᵖ e R) a := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (smallRadical Rᵐᵒᵖ e R) x
    change (smallRadical Rᵐᵒᵖ e R).mkQ (unop a.val * x) =
      (smallRadical Rᵐᵒᵖ e R).mkQ (x * unop a.val)
    congr 1
    exact congrArg unop (Subring.mem_center_iff.mp a.property (op x))
  change PartialHom.comp w (PartialHom.ofLinearMap _) =
    PartialHom.comp (PartialHom.ofLinearMap _) w
  rw [he, hs]
  induction w using Quotient.inductionOn with | _ w =>
  apply Quotient.sound
  apply Representative.rel_of_eq
  intro x hx hy
  have hm := w.val.toFun.map_smul a.val (⟨x, w.pullback_le _ hy⟩ : w.val.domain)
  exact hm

end CentralScalars

/-! ## Unit germs -/

section UnitGerms

variable {R : Type u} [Ring R] [IsNoetherian Rᵐᵒᵖ R] {e : ℕ}

/-- The germ of `R → R/J, r ↦ x r + J` is epic iff `Kdim R/(J + xR) < e`. -/
theorem quotient_section_epic_iff (J : Submodule Rᵐᵒᵖ R) (x : R) :
    Hom.Epic (Hom.ofLinearMap (e := e) (J.mkQ.comp (leftMulLinear x))) ↔
      Module.Small Rᵐᵒᵖ e (R ⧸ (J ⊔ principalRightIdeal x)) := by
  rw [Hom.epic_ofLinearMap_iff]
  have hr : (J.mkQ.comp (leftMulLinear x)).range =
      (principalRightIdeal x).map J.mkQ := by
    rw [LinearMap.range_comp]
    rfl
  rw [hr]
  exact Module.small_linearEquiv_iff e
    (Submodule.quotientQuotientEquivQuotientSup J (principalRightIdeal x))

/-- **Unit germs.** For the unit germ `q_J` of `R/J` and `x ∈ R`,
the germ `q_J x` is epic iff `Kdim R/(J + xR) < e`. -/
theorem smul_mkQ_epic_iff (J : Submodule Rᵐᵒᵖ R) (x : R) :
    Hom.Epic (op x • Hom.ofLinearMap (e := e) J.mkQ) ↔
      Module.Small Rᵐᵒᵖ e (R ⧸ (J ⊔ principalRightIdeal x)) := by
  rw [← quotient_section_epic_iff]
  have he : op x • Hom.ofLinearMap (e := e) J.mkQ =
      Hom.ofLinearMap (e := e) (J.mkQ.comp (leftMulLinear x)) := by
    change Hom.comp (Hom.ofLinearMap J.mkQ) (Hom.ofLinearMap (Section.leftMul x)) = _
    rw [← Hom.ofLinearMap_comp]
    rfl
  rw [he]

end UnitGerms

/-! ## Pencil stability -/

section Stability

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [IsNoetherian Rᵐᵒᵖ M] {k : Type*} [Field k] [Algebra k R] {e : ℕ}

/-- **Pencil stability for sections.** If `v` is an epic germ of a module `M`
with `Kdim M ≤ e` and `u` is any germ, then `v + u λ` is epic for all but
finitely many central `λ ∈ k`. -/
theorem germ_pencil_finite (hM : Module.DevLE Rᵐᵒᵖ e M)
    (F : Module.CriticalFiltration Rᵐᵒᵖ e M) (v u : Section R e M) (hv : Hom.Epic v) :
    {c : k | ¬ Hom.Epic (v + op (algebraMap k R c) • u)}.Finite := by
  classical
  have hfin : (⋃ i : F.TopIndex,
      {c : k | ¬ Function.Injective (fun h : Hom Rᵐᵒᵖ e M (F.TopFactor i) =>
        Hom.comp h (v + op (algebraMap k R c) • u))}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    let := End.divisionRing (F.topFactor_critical i)
    let := Hom.finite_of_devLE hM (F.topFactor_critical i)
    let κ : k →+* End Rᵐᵒᵖ e (F.TopFactor i) :=
      End.centralMap.comp (oppositeCentralField (R := R) k)
    have hκ : ∀ c x, κ c * x = x * κ c := fun c x =>
      (End.centralMap_commute (oppositeCentralField (R := R) k c) x).eq
    refine (centralPencil_injective_finite κ hκ (Hom.precompLinear v)
      (Hom.precompLinear u) (fun h h' he => hv.right_cancel h h' he)).subset ?_
    intro c hc hinj
    apply hc
    have heq : (fun h : Hom Rᵐᵒᵖ e M (F.TopFactor i) =>
        Hom.comp h (v + op (algebraMap k R c) • u)) =
        centralPencil κ hκ (Hom.precompLinear v) (Hom.precompLinear u) c := by
      funext h
      rw [Hom.comp_add]
      change Hom.comp h v + Hom.comp h (Hom.comp u (Hom.ofLinearMap
          (Section.leftMul (algebraMap k R c)))) = Hom.comp h v + κ c • Hom.comp h u
      rw [← Hom.comp_assoc]
      exact congrArg (Hom.comp h v + ·)
        (section_central_scalar (oppositeCentralField (R := R) k c) (Hom.comp h u))
    rw [heq]
    exact hinj
  refine hfin.subset fun c hc => ?_
  by_contra hn
  apply hc
  refine (Hom.epic_iff_injective_comp_topFactors hM F _).mpr fun i => ?_
  by_contra hi
  exact hn (Set.mem_iUnion.mpr ⟨i, hi⟩)

/-- **Pencil stability for right ideals.** If `Kdim(R/J) ≤ e` and
`Kdim R/(J + fR) < e`, then `Kdim R/(J + (f + λ g)R) < e` for all but
finitely many central `λ ∈ k`. -/
theorem quotient_pencil_finite [IsNoetherian Rᵐᵒᵖ R]
    {J : Submodule Rᵐᵒᵖ R} (hJ : Module.DevLE Rᵐᵒᵖ e (R ⧸ J)) {f : R}
    (hf : Module.Small Rᵐᵒᵖ e (R ⧸ (J ⊔ principalRightIdeal f))) (g : R) :
    {c : k | ¬ Module.Small Rᵐᵒᵖ e
      (R ⧸ (J ⊔ principalRightIdeal (f + algebraMap k R c * g)))}.Finite := by
  classical
  let F := Classical.choice hJ.nonempty_criticalFiltration
  have hv : Hom.Epic (op f • Hom.ofLinearMap (e := e) J.mkQ) :=
    (smul_mkQ_epic_iff J f).mpr hf
  have hfin := germ_pencil_finite (k := k) hJ F
    (op f • Hom.ofLinearMap (e := e) J.mkQ) (op g • Hom.ofLinearMap (e := e) J.mkQ) hv
  refine hfin.subset fun c hc => ?_
  have heq : op (f + algebraMap k R c * g) • Hom.ofLinearMap (e := e) J.mkQ =
      op f • Hom.ofLinearMap (e := e) J.mkQ +
        op (algebraMap k R c) • (op g • Hom.ofLinearMap (e := e) J.mkQ) := by
    rw [Algebra.commutes c g, op_add, add_smul, Section.right_action_assoc]
  exact fun hep => hc ((smul_mkQ_epic_iff J _).mp (heq.symm ▸ hep))

end Stability

/-! ## Affine selection and one-step dimension drop -/

section FiniteSelection

variable {R : Type*} [Ring R] [IsSimpleRing R] [IsNoetherian Rᵐᵒᵖ R]
variable {ι k : Type*} [Field k] [Infinite k]
variable {Eᵢ Dᵢ Wᵢ : ι → Type*}
variable [∀ i, DivisionRing (Eᵢ i)]
variable [∀ i, AddCommGroup (Dᵢ i)] [∀ i, Module (Eᵢ i) (Dᵢ i)]
variable [∀ i, Module.Finite (Eᵢ i) (Dᵢ i)]
variable [∀ i, AddCommGroup (Wᵢ i)] [∀ i, Module (Eᵢ i) (Wᵢ i)]
variable [∀ i, Module Rᵐᵒᵖ (Wᵢ i)] [∀ i, SMulCommClass Rᵐᵒᵖ (Eᵢ i) (Wᵢ i)]

/-- Finite affine selection in Goldie-torsion bimodules, direction form
(Steps 1 and 2 of one-step drop). Let `Pᵢ` be injective maps from
finite-dimensional spaces into Goldie-torsion bimodules `Wᵢ`, `x ∈ R` and
`t ≠ 0`. There is `H₀` such that `d ↦ Pᵢ(d) (x + σ(c) H₀ t)` is injective for
all `i ∈ s` and all but finitely many central scalars `c`. -/
theorem exists_affine_direction_of_goldie
    (hW : ∀ i, IsGoldieTorsion R (Wᵢ i))
    (σ : k →+* R) (κ : ∀ i, k →+* Eᵢ i)
    (hκ : ∀ i c a, κ i c * a = a * κ i c)
    (hscalar : ∀ i c (w : Wᵢ i), op (σ c) • w = κ i c • w)
    (P : ∀ i, Dᵢ i →ₗ[Eᵢ i] Wᵢ i) (hP : ∀ i, Function.Injective (P i))
    (s : Finset ι) (x : R) {t : R} (ht : t ≠ 0) :
    ∃ H : R, {c : k | ∃ i ∈ s, ¬ Function.Injective
      (fun d => op (x + σ c * H * t) • P i d)}.Finite := by
  classical
  let F (i : ι) (r : R) : Dᵢ i →ₗ[Eᵢ i] Wᵢ i :=
    (rightMulLinear (E := Eᵢ i) (r * t)).comp (P i)
  have hF (i : ι) (r r' : R) (c : k) (d : Dᵢ i) :
      F i (r + σ c * r') d = F i r d + κ i c • F i r' d := by
    change op ((r + σ c * r') * t) • P i d =
      op (r * t) • P i d + κ i c • (op (r' * t) • P i d)
    rw [add_mul, op_add, add_smul, mul_assoc]
    congr 1
    rw [op_mul, mul_smul, hscalar, smul_comm]
  -- Step 1: one `H₀` making `d ↦ Pᵢ(d) H₀ t` injective for every `i ∈ s`.
  obtain ⟨H, hH⟩ := exists_simultaneously_injective σ κ hκ F hF s (fun i _ =>
    (hW i).exists_injective_right_mul σ (κ i) (hκ i) (hscalar i) (P i) (hP i) ht)
  -- Step 2: reversed pencil for `x + λ H₀ t`.
  let A (i : ι) : Dᵢ i →ₗ[Eᵢ i] Wᵢ i :=
    (rightMulLinear (E := Eᵢ i) x).comp (P i)
  have hfinite : (⋃ i ∈ s,
      {c | ¬ Function.Injective (centralPencil (κ i) (hκ i) (A i) (F i H) c)}).Finite :=
    s.finite_toSet.biUnion fun i hi =>
      reversed_centralPencil_injective_finite (κ i) (hκ i) _ _ (hH i hi)
  refine ⟨H, hfinite.subset ?_⟩
  rintro c ⟨i, hi, hbad⟩
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
  have heq : (fun d => op (x + σ c * H * t) • P i d) =
      centralPencil (κ i) (hκ i) (A i) (F i H) c := by
    funext d
    change op (x + σ c * H * t) • P i d =
      op x • P i d + κ i c • (op (H * t) • P i d)
    have hscaled : op (σ c * (H * t)) • P i d =
        κ i c • (op (H * t) • P i d) := by
      rw [op_mul, mul_smul, hscalar, smul_comm]
    rw [op_add, add_smul, mul_assoc, hscaled]
  change ¬ Function.Injective (centralPencil (κ i) (hκ i) (A i) (F i H) c)
  rwa [← heq]

/-- Finite affine selection in Goldie-torsion bimodules: some `H` makes every
`d ↦ Pᵢ(d) (x + H t)` injective. -/
theorem exists_affine_source_of_goldie
    (hW : ∀ i, IsGoldieTorsion R (Wᵢ i))
    (σ : k →+* R) (κ : ∀ i, k →+* Eᵢ i)
    (hκ : ∀ i c a, κ i c * a = a * κ i c)
    (hscalar : ∀ i c (w : Wᵢ i), op (σ c) • w = κ i c • w)
    (P : ∀ i, Dᵢ i →ₗ[Eᵢ i] Wᵢ i) (hP : ∀ i, Function.Injective (P i))
    (s : Finset ι) (x : R) {t : R} (ht : t ≠ 0) :
    ∃ H : R, ∀ i ∈ s, Function.Injective (fun d => op (x + H * t) • P i d) := by
  obtain ⟨H, hH⟩ := exists_affine_direction_of_goldie hW σ κ hκ hscalar P hP s x ht
  obtain ⟨c, hc⟩ := hH.exists_notMem
  refine ⟨σ c * H, ?_⟩
  intro i hi
  by_contra hbad
  exact hc ⟨i, hi, hbad⟩

end FiniteSelection

section OneStepDrop

variable {R : Type u} [Ring R] [IsSimpleRing R] [IsNoetherian Rᵐᵒᵖ R]

/-- **One-step dimension drop.** Assume (S), (N), (Z). If `J` is a right ideal
containing a regular element with `Kdim(R/J) ≤ e`, then for every `x ∈ R` and
every nonzero `t ∈ R` there is `H ∈ R` with `Kdim R/(J + (x + H t)R) < e`. -/
theorem exists_affine_drop (k : Type*) [Field k] [Infinite k] [Algebra k R]
    {J : Submodule Rᵐᵒᵖ R} {e : ℕ} (hreg : ∃ s ∈ J, s ∈ R⁰)
    (hJ : Module.DevLE Rᵐᵒᵖ e (R ⧸ J)) (x : R) {t : R} (ht : t ≠ 0) :
    ∃ H : R, Module.Small Rᵐᵒᵖ e (R ⧸ (J ⊔ principalRightIdeal (x + H * t))) := by
  classical
  obtain ⟨s, hsJ, hs⟩ := hreg
  have hT : IsGoldieTorsion R (R ⧸ J) := isGoldieTorsion_quotient hsJ hs
  let F : Module.CriticalFiltration Rᵐᵒᵖ e (R ⧸ J) :=
    Classical.choice hJ.nonempty_criticalFiltration
  let C (i : F.TopIndex) := F.TopFactor i
  have hC (i : F.TopIndex) : Module.Critical Rᵐᵒᵖ e (C i) := F.topFactor_critical i
  have htC (i : F.TopIndex) : IsGoldieTorsion R (C i) := by
    let U := F.toRelSeries i.val.succ
    let V := (F.toRelSeries i.val.castSucc).comap U.subtype
    exact IsGoldieTorsion.of_surjective V.mkQ V.mkQ_surjective
      (IsGoldieTorsion.of_injective U.subtype Subtype.val_injective hT)
  let : ∀ i : F.TopIndex, DivisionRing (End Rᵐᵒᵖ e (C i)) := fun i => End.divisionRing (hC i)
  let : ∀ i : F.TopIndex, Module.Finite (End Rᵐᵒᵖ e (C i))
      (Hom Rᵐᵒᵖ e (R ⧸ J) (C i)) := fun i => Hom.finite_of_devLE hJ (hC i)
  let κ (i : F.TopIndex) : k →+* End Rᵐᵒᵖ e (C i) :=
    End.centralMap.comp (oppositeCentralField (R := R) k)
  let q : Section R e (R ⧸ J) := Hom.ofLinearMap J.mkQ
  have hq : Hom.Epic q := Hom.epic_ofLinearMap_of_surjective _ (Submodule.mkQ_surjective _)
  let P (i : F.TopIndex) := Hom.precompLinear (C := C i) q
  obtain ⟨H, hH⟩ := exists_affine_source_of_goldie
    (fun i => isGoldieTorsion_section (hC i) (htC i))
    (algebraMap k R) κ
    (fun i c y => (End.centralMap_commute (oppositeCentralField (R := R) k c) y).eq)
    (fun i c w => section_central_scalar (oppositeCentralField (R := R) k c) w)
    P (fun _ => hq.right_cancel) Finset.univ x ht
  refine ⟨H, (smul_mkQ_epic_iff J (x + H * t)).mp ?_⟩
  refine (Hom.epic_iff_injective_comp_topFactors hJ F _).mpr fun i => ?_
  have hi := hH i (Finset.mem_univ i)
  convert hi using 1
  funext h
  exact (Hom.comp_assoc h q (Hom.ofLinearMap (Section.leftMul (x + H * t)))).symm

end OneStepDrop

end GeneralizedStafford
