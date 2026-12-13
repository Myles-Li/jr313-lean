import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section

/-!
A proof of Jentzen and Riekert, Conjecture 3.13 (arXiv:2402.05155).
The final theorem is about the infimum of the actual integral over network parameters.
The span argument below uses a finite inequality in place of weak convergence.
Dot selected this question and supplied the original proof without the account
holder's prior knowledge or participation in the solution. Codex developed this
formalization afterwards. See the accompanying note for context and prior work.
-/

namespace JR313

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def best (f : H) (S : Set H) : ℝ := sInf ((fun x => ‖f - x‖ ^ 2) '' S)

omit [InnerProductSpace ℝ H] in
lemma best_le (f : H) {S : Set H} {x : H} (hx : x ∈ S) : best f S ≤ ‖f - x‖ ^ 2 := by
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact sq_nonneg _

/-- Rescale the entire output along its own line, including its bias. -/
lemma rescale (f y : H) :
    ∃ c : ℝ, ⟪f - c • y, c • y⟫ = 0 ∧ ‖f - c • y‖ ^ 2 ≤ ‖f - y‖ ^ 2 := by
  by_cases h : y = 0
  · exact ⟨0, by simp [h]⟩
  let c := ⟪f, y⟫ / ‖y‖ ^ 2
  have hc : ⟪f - c • y, y⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)), sub_self]
  have hp : ⟪f - c • y, c • y⟫ = 0 := by rw [real_inner_smul_right, hc, mul_zero]
  refine ⟨c, hp, ?_⟩
  have he := norm_sub_sq_real (f - c • y) (y - c • y)
  rw [sub_sub_sub_cancel_right, inner_sub_right, hc, hp] at he
  linarith only [he, sq_nonneg ‖y - c • y‖]

/-- A lower bound for all one-feature corrections gives a quadratic bound
for each *fixed* vector in the algebraic span. No infinite sum is used. -/
lemma span_bound (f : H) (S D : Set H) (a : ℝ)
    (base : ∀ p ∈ S, a ≤ ‖f - p‖ ^ 2)
    (step : ∀ p ∈ S, ∀ d ∈ D, ∀ t : ℝ, a ≤ ‖f - (p + t • d)‖ ^ 2)
    {g : H} (hg : g ∈ Submodule.span ℝ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ t : ℝ,
      a ≤ ‖f - p‖ ^ 2 - 2 * t * ⟪f - p, g⟫ + t ^ 2 * C := by
  induction hg using Submodule.span_induction with
  | mem d hd =>
    refine ⟨‖d‖ ^ 2, sq_nonneg _, ?_⟩
    intro p hp t
    have hb := step p hp d hd t
    rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hb
    linarith only [hb]
  | zero =>
    exact ⟨0, le_rfl, fun p hp t => by simpa using base p hp⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, hA, ax⟩ := hx
    obtain ⟨B, hB, ay⟩ := hy
    refine ⟨2 * (A + B), by positivity, ?_⟩
    intro p hp t
    rw [inner_add_right]
    linarith only [ax p hp (2*t), ay p hp (2*t)]
  | smul s x _ hx =>
    obtain ⟨A, hA, ax⟩ := hx
    refine ⟨s ^ 2 * A, by positivity, ?_⟩
    intro p hp t
    rw [real_inner_smul_right]
    linarith only [ax p hp (t*s)]

/-- No attainment, compactness of the parameters or optimal atom is assumed. -/
theorem strict_best (f : H) (S T D : Set H) (ne : S.Nonempty)
    (scale : ∀ y ∈ S, ∀ c : ℝ, c • y ∈ S)
    (add : ∀ p ∈ S, ∀ d ∈ D, ∀ t : ℝ, p + t • d ∈ T)
    (dense : (Submodule.span ℝ D).topologicalClosure = ⊤)
    (pos : 0 < best f S) : best f T < best f S := by
  by_contra! plateau
  let a := best f S
  have hcl : f ∈ closure (↑(Submodule.span ℝ D) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, dense]
    trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt a) (Real.sqrt_pos.2 pos)
  rw [dist_eq_norm, Real.lt_sqrt (norm_nonneg _)] at hfg
  obtain ⟨C, hC, bound⟩ := span_bound f S D a (fun _ hp => best_le f hp)
    (fun p hp d hd t => plateau.trans (best_le f (add p hp d hd t))) hg
  let δ := a - ‖f - g‖ ^ 2
  have hd : 0 < δ := sub_pos.mpr hfg
  let t := δ / (C + 1)
  have ht : 0 < t := div_pos hd (by positivity)
  have htδ : t * (C + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have hgap : a + t ^ 2 ≤ best f S := by
    refine le_csInf (ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, ho, hproj⟩ := rescale f y
    have hp := scale y hy c
    have hid : ⟪f - c • y, f⟫ = ‖f - c • y‖ ^ 2 := by
      have H1 := real_inner_self_eq_norm_sq (f - c • y)
      rw [inner_sub_right, ho, sub_zero] at H1
      exact H1
    have htest := norm_sub_sq_real (f - c • y) (f - g)
    rw [inner_sub_right, hid] at htest
    have hcorr : δ ≤ 2 * ⟪f - c • y, g⟫ := by
      have hb : a ≤ ‖f - c • y‖ ^ 2 := best_le f hp
      unfold δ
      linarith only [htest, hb, sq_nonneg ‖f - c • y - (f - g)‖]
    linarith only [bound _ hp t, hproj, mul_le_mul_of_nonneg_left hcorr ht.le,
      congrArg (fun z : ℝ => t * z) htδ]
  exact (not_le.mpr (lt_add_of_pos_right a (pow_pos ht 2))) hgap

end Hilbert

/-- Output bias, output weights and the parameters of each single unit. -/
structure Params (ι : Type*) (h : ℕ) where
  bias : ℝ
  weight : Fin h → ℝ
  unit : Fin h → ι

section Network
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def realization (e : H) (D : ι → H) {h : ℕ} (θ : Params ι h) : H :=
  θ.bias • e + ∑ i, θ.weight i • D (θ.unit i)

def outputs (e : H) (D : ι → H) (h : ℕ) : Set H :=
  range (realization e D (h := h))

theorem strict_outputs [Nonempty ι] (f e : H) (D : ι → H) (h : ℕ)
    (dense : (Submodule.span ℝ (range D)).topologicalClosure = ⊤)
    (pos : 0 < best f (outputs e D h)) :
    best f (outputs e D (h+1)) < best f (outputs e D h) := by
  apply strict_best f _ _ (range D) _ _ _ dense pos
  · obtain ⟨j⟩ := ‹Nonempty ι›
    let θ : Params ι h := ⟨0, fun _ => 0, fun _ => j⟩
    exact ⟨realization e D θ, θ, rfl⟩
  · rintro _ ⟨θ, rfl⟩ c
    refine ⟨⟨c * θ.bias, fun i => c * θ.weight i, θ.unit⟩, ?_⟩
    simp only [realization, smul_add, Finset.smul_sum, smul_smul]
  · rintro _ ⟨θ, rfl⟩ _ ⟨j, rfl⟩ t
    refine ⟨⟨θ.bias, Fin.cons t θ.weight, Fin.cons j θ.unit⟩, ?_⟩
    simp only [realization, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [add_comm (t • D j), ← add_assoc]

end Network

section Measure
variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral criterion from Definition 3.7, with an arbitrary index set. -/
def Discriminatory (φ : ι → X → ℝ) : Prop :=
  ∀ u : X → ℝ, Measurable u → Integrable u μ →
    (∀ j, (∫ x, φ j x * u x ∂μ) = 0) → u =ᵐ[μ] 0

/-- Risk is defined here using ordinary real functions, before passing to L². -/
def risk (f : X → ℝ) (φ : ι → X → ℝ) (h : ℕ) : ℝ :=
  ⨅ θ : Params ι h, ∫ x,
    (θ.bias + (∑ i, θ.weight i * φ (θ.unit i) x) - f x) ^ 2 ∂μ

lemma dense_of_discriminatory {φ : ι → X → ℝ} (disc : Discriminatory μ φ)
    (D : ι → Lp ℝ 2 μ) (hD : ∀ j, D j =ᵐ[μ] φ j) :
    (Submodule.span ℝ (range D)).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have orth := (Submodule.mem_orthogonal _ _).mp hu
  apply Lp.ext
  refine EventuallyEq.trans (disc u (Lp.stronglyMeasurable u).measurable
    ((Lp.memLp u).integrable (by norm_num)) ?_) (Lp.coeFn_zero ℝ 2 μ).symm
  intro j
  have hj := orth (D j) (Submodule.subset_span (mem_range_self j))
  rw [L2.inner_def] at hj
  refine Eq.trans (integral_congr_ae ?_) hj
  filter_upwards [hD j] with x hx
  rw [Real.inner_apply, hx]

omit [IsFiniteMeasure μ] in
lemma realization_ae {φ : ι → X → ℝ} (e : Lp ℝ 2 μ) (he : e =ᵐ[μ] fun _ => (1:ℝ))
    (D : ι → Lp ℝ 2 μ) (hD : ∀ j, D j =ᵐ[μ] φ j)
    {h : ℕ} (θ : Params ι h) :
    (realization e D θ : Lp ℝ 2 μ) =ᵐ[μ] fun x => θ.bias + ∑ i, θ.weight i * φ (θ.unit i) x := by
  let v : Fin h → Lp ℝ 2 μ := fun i => θ.weight i • D (θ.unit i)
  have hv : ∀ᵐ x ∂μ, ∀ i, v i x = θ.weight i * φ (θ.unit i) x := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (θ.weight i) (D (θ.unit i)), hD (θ.unit i)] with x hx hj
    simp only [v, hx, Pi.smul_apply, hj, smul_eq_mul]
  unfold realization
  filter_upwards [Lp.coeFn_add (θ.bias • e) (∑ i, v i), Lp.coeFn_smul θ.bias e,
    he, Lp.coeFn_finsetSum Finset.univ v, hv] with x ha hb h1 hs hw
  change ((θ.bias • e + ∑ i, v i) : Lp ℝ 2 μ) x = _
  simp only [ha, Pi.add_apply, hb, Pi.smul_apply, h1, smul_eq_mul, mul_one, hs,
    Finset.sum_apply, hw]

omit [IsFiniteMeasure μ] in
lemma risk_eq_best {φ : ι → X → ℝ} {f : X → ℝ} (F e : Lp ℝ 2 μ)
    (hf : F =ᵐ[μ] f) (he : e =ᵐ[μ] fun _ => (1:ℝ))
    (D : ι → Lp ℝ 2 μ) (hD : ∀ j, D j =ᵐ[μ] φ j) (h : ℕ) :
    risk μ f φ h = best F (outputs e D h) := by
  unfold best outputs
  rw [← Set.range_comp]
  unfold risk iInf
  congr 2
  funext θ
  change _ = ‖F - realization e D θ‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F (realization e D θ), hf, realization_ae μ e he D hD θ]
    with x hs hx hr
  simp only [Real.inner_apply, hs, Pi.sub_apply, hx, hr]
  ring

theorem strict_risk [Nonempty ι] {φ : ι → X → ℝ} {f : X → ℝ}
    (hf : MemLp f 2 μ) (hφ : ∀ j, MemLp (φ j) 2 μ)
    (disc : Discriminatory μ φ) (h : ℕ) (pos : 0 < risk μ f φ h) :
    risk μ f φ (h+1) < risk μ f φ h := by
  let F := hf.toLp f
  let e : Lp ℝ 2 μ := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  let D := fun j => (hφ j).toLp (φ j)
  have he : e =ᵐ[μ] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  have hD : ∀ j, D j =ᵐ[μ] φ j := fun j => (hφ j).coeFn_toLp
  have eqn := risk_eq_best μ F e hf.coeFn_toLp he D hD
  rw [eqn] at pos
  rw [eqn, eqn]
  exact strict_outputs F e D h (dense_of_discriminatory μ disc D hD) pos

end Measure

/-- Compact input cube, equipped with the induced Borel measurable space. -/
abbrev Cube (d : ℕ) (a b : ℝ) :=
  ↥(Set.Icc (fun _ : Fin d => a) (fun _ : Fin d => b))

abbrev UnitParam (d : ℕ) := (Fin d → ℝ) × ℝ

def affine {d : ℕ} {a b : ℝ} (j : UnitParam d) (x : Cube d a b) : ℝ :=
  (∑ k, j.1 k * x.val k) + j.2

def ridge {d : ℕ} {a b : ℝ} (σ : ℝ → ℝ) (j : UnitParam d) (x : Cube d a b) : ℝ :=
  σ (affine j x)

def LocallyBounded (σ : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, ∃ M : ℝ, ∀ᶠ y in 𝓝 z, ‖σ y‖ ≤ M

lemma compact_bound {σ : ℝ → ℝ} (loc : LocallyBounded σ) {s : Set ℝ} (hs : IsCompact s) :
    ∃ C : ℝ, ∀ z ∈ s, ‖σ z‖ ≤ C := by
  choose M hM using loc
  let U := fun z => {y | ‖σ y‖ ≤ M z}
  obtain ⟨t, _, ht⟩ := hs.elim_nhdsWithin_subcover U
    (fun z _ => mem_nhdsWithin_of_mem_nhds (hM z))
  obtain ⟨C, hC⟩ := (t.finite_toSet.image M).bddAbove
  refine ⟨C, ?_⟩
  intro z hz
  obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.mp (ht hz)
  exact le_trans (show ‖σ z‖ ≤ M y from hy) (hC ⟨y, hyt, rfl⟩)

variable {d : ℕ} {a b : ℝ} {μ : Measure (Cube d a b)} [IsFiniteMeasure μ]
    {σ : ℝ → ℝ} {f : Cube d a b → ℝ}

lemma ridge_memLp (hm : Measurable σ) (loc : LocallyBounded σ) (j : UnitParam d) :
    MemLp (ridge σ j) 2 μ := by
  have ha : Continuous (affine j : Cube d a b → ℝ) := by
    unfold affine
    refine Continuous.add ?_ continuous_const
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)
  obtain ⟨C, hC⟩ := compact_bound loc (isCompact_range ha)
  exact MemLp.of_bound (hm.comp ha.measurable).aestronglyMeasurable C
    (Eventually.of_forall (fun x => hC _ (mem_range_self x)))

/-- The positive-risk form. The argument also works for a degenerate cube or d = 0. -/
theorem conjecture_3_13_pos (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B)
    (hm : Measurable σ) (loc : LocallyBounded σ) (disc : Discriminatory μ (ridge σ))
    (h : ℕ) (hp : 0 < risk μ f (ridge σ) h) :
    risk μ f (ridge σ) (h+1) < risk μ f (ridge σ) h := by
  obtain ⟨B, hB⟩ := hb
  exact strict_risk μ (MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB))
    (ridge_memLp hm loc) disc h hp

/-- Infimum of the zero-risk widths, with the empty infimum equal to infinity. -/
def firstZero (I : ℕ → ℝ) : WithTop ℕ := ⨅ k : {n : ℕ // I n = 0}, (k.val : WithTop ℕ)

/-- Jentzen–Riekert, Conjecture 3.13, in the h < K formulation. -/
theorem conjecture_3_13 (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B)
    (hm : Measurable σ) (loc : LocallyBounded σ) (disc : Discriminatory μ (ridge σ))
    (h : ℕ) (hk : (h : WithTop ℕ) < firstZero (risk μ f (ridge σ))) :
    risk μ f (ridge σ) (h+1) < risk μ f (ridge σ) h := by
  apply conjecture_3_13_pos hf hb hm loc disc h
  have hn : risk μ f (ridge σ) h ≠ 0 := by
    intro hz
    exact (not_le.mpr hk) (iInf_le (fun k : {n : ℕ // risk μ f (ridge σ) n = 0} =>
      (k.val : WithTop ℕ)) ⟨h, hz⟩)
  apply lt_of_le_of_ne _ (Ne.symm hn)
  have : Nonempty (Params (UnitParam d) h) := ⟨⟨0, fun _ => 0, fun _ => (0, 0)⟩⟩
  apply le_ciInf
  intro θ
  exact integral_nonneg (fun _ => sq_nonneg _)

#print axioms JR313.conjecture_3_13_pos
#print axioms JR313.conjecture_3_13

end JR313
