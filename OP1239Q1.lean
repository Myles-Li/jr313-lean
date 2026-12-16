import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace OP1239

/- Strict decrease of best squared error. The proof uses finite combinations
and a relaxed greedy step, as in Barron, Cohen, Dahmen & DeVore (2008),
proof of Theorem 2.4. No best element or maximizing atom is assumed. -/
section Geometry
variable {H : Type*} [NormedAddCommGroup H]

def best (f : H) (A : Set H) : ℝ := sInf ((fun g => ‖f - g‖ ^ 2) '' A)

lemma best_le (f : H) {A : Set H} {g : H} (hg : g ∈ A) :
    best f A ≤ ‖f - g‖ ^ 2 := by
  apply csInf_le _ (mem_image_of_mem _ hg)
  exact ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _⟩

lemma best_nonneg (f : H) {A : Set H} (ha : A.Nonempty) : 0 ≤ best f A := by
  apply le_csInf (ha.image _)
  rintro _ ⟨x, _, rfl⟩
  exact sq_nonneg _

variable [InnerProductSpace ℝ H]

private lemma step {A B D : Set H} (f : H) (incl : A ⊆ B)
    (extend : ∀ g ∈ A, ∀ x ∈ D, ∀ t : ℝ, g + t • x ∈ B)
    {q : H} (hq : q ∈ Submodule.span ℝ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ A, ∀ t : ℝ,
      best f B ≤ ‖f - g‖ ^ 2 - 2*t*⟪f - g, q⟫_ℝ + t^2*C := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    refine ⟨‖x‖^2, sq_nonneg _, fun g hg t => ?_⟩
    have h := best_le f (extend g hg x hx t)
    rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at h
    linarith
  | zero =>
    refine ⟨0, le_rfl, fun g hg t => ?_⟩
    simpa using best_le f (incl hg)
  | add x y _ _ ix iy =>
    obtain ⟨C,hC,hx⟩ := ix
    obtain ⟨K,hK,hy⟩ := iy
    refine ⟨2*(C+K), by positivity, fun g hg t => ?_⟩
    rw [inner_add_right]
    linarith [hx g hg (2*t), hy g hg (2*t)]
  | smul a x _ ix =>
    obtain ⟨C,hC,hx⟩ := ix
    refine ⟨a^2*C, by positivity, fun g hg t => ?_⟩
    rw [real_inner_smul_right]
    linarith [hx g hg (a*t)]

private lemma mix (u v : H) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖(1-t) • u + t • v‖^2 ≤ (1-t)*‖u‖^2 + t*‖v‖^2 := by
  have e : ‖(1-t) • u + t • v‖^2 + t*(1-t)*‖u-v‖^2 =
      (1-t)*‖u‖^2 + t*‖v‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  have h := mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le)) (sq_nonneg ‖u-v‖)
  linarith

theorem strict_best (f : H) {A B D : Set H} (ha : A.Nonempty) (incl : A ⊆ B)
    (scale : ∀ g ∈ A, ∀ t : ℝ, t • g ∈ A)
    (extend : ∀ g ∈ A, ∀ x ∈ D, ∀ t : ℝ, g + t • x ∈ B)
    (hd : Dense (Submodule.span ℝ D : Set H)) (hp : 0 < best f A) :
    best f B < best f A := by
  obtain ⟨q,hq,hlt⟩ := Metric.mem_closure_iff.mp (hd f) _ (Real.sqrt_pos.mpr hp)
  rw [dist_eq_norm] at hlt
  have hq' := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hlt
  rw [Real.sq_sqrt hp.le] at hq'
  obtain ⟨C,hC,hs⟩ := step f incl extend hq
  let d := best f A - ‖f-q‖^2
  have hd' : 0 < d := sub_pos.mpr hq'
  let t := d / (C+d+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < C+d+1)).mpr (by linarith)
  have htC : t*C < d := by
    have he : t * (C+d+1) = d := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left (by linarith : C < C+d+1) ht).trans_eq he
  have hl : (best f B - t*‖f-q‖^2 - t^2*C)/(1-t) ≤ best f A := by
    apply le_csInf (ha.image _)
    rintro _ ⟨g,hg,rfl⟩
    apply (div_le_iff₀ (sub_pos.mpr ht')).mpr
    have h := hs _ (scale g hg (1-t)) t
    have hm := mix (f-g) (f-q) ht ht'
    rw [show (1-t) • (f-g) + t • (f-q) = (f - (1-t) • g) - t • q by module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul t, Real.norm_eq_abs,
      mul_pow, sq_abs] at hm
    linarith [sq_nonneg ‖t • q‖, mul_nonneg (sq_nonneg t) (sq_nonneg ‖q‖)]
  have h1 := (div_le_iff₀ (sub_pos.mpr ht')).mp hl
  have h2 := mul_lt_mul_of_pos_left htC ht
  unfold d at h2
  linarith
end Geometry

section Networks
variable {X P : Type*} [MeasurableSpace X] {μ : Measure X}
variable [IsFiniteMeasure μ]

def Discriminatory (μ : Measure X) (φ : P → X → ℝ) : Prop :=
  ∀ u : X → ℝ, Measurable u → Integrable u μ →
    (∀ p, (∫ x, φ p x * u x ∂μ) = 0) → u =ᵐ[μ] 0

def realizations (one : Lp ℝ 2 μ) (D : P → Lp ℝ 2 μ) (h : ℕ) : Set (Lp ℝ 2 μ) :=
  {g | ∃ (c : ℝ) (v : Fin h → ℝ) (p : Fin h → P),
    g = c • one + ∑ i, v i • D (p i)}

def risk (μ : Measure X) (f : X → ℝ) (φ : P → X → ℝ) (h : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ (c : ℝ) (v : Fin h → ℝ) (p : Fin h → P),
    z = ∫ x, (c + ∑ i, v i * φ (p i) x - f x)^2 ∂μ}

def cutoff (I : ℕ → ℝ) : WithTop ℕ :=
  sInf (insert ⊤ ((fun n : ℕ => (n : WithTop ℕ)) '' {n | I n = 0}))

lemma dense_of_disc {φ : P → X → ℝ} (hφ : ∀ p, MemLp (φ p) 2 μ)
    (hd : Discriminatory μ φ) :
    Dense (Submodule.span ℝ (range fun p => (hφ p).toLp (φ p)) : Set (Lp ℝ 2 μ)) := by
  let K := Submodule.span ℝ (range fun p => (hφ p).toLp (φ p))
  have hK : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    apply Lp.ext
    refine EventuallyEq.trans (hd u (Lp.stronglyMeasurable u).measurable
      ((Lp.memLp u).integrable (by norm_num)) ?_) (Lp.coeFn_zero ℝ 2 μ).symm
    intro p
    have he := (K.mem_orthogonal u).mp hu ((hφ p).toLp (φ p))
      (Submodule.subset_span (mem_range_self p))
    rw [L2.inner_def] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [(hφ p).coeFn_toLp] with x hx
    simp only [Real.inner_apply, hx]
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← K.orthogonal_orthogonal_eq_closure, hK, Submodule.bot_orthogonal_eq_top]

omit [IsFiniteMeasure μ] in
lemma sum_ae {h : ℕ} (D : Fin h → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i, D i : Lp ℝ 2 μ) x = ∑ i, D i x := by
  suffices ∀ s : Finset (Fin h), ∀ᵐ x ∂μ, (∑ i ∈ s, D i : Lp ℝ 2 μ) x = ∑ i ∈ s, D i x
    from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih, Lp.coeFn_add (D i) (∑ j ∈ s, D j)] with x hx hax
    simp only [hax, Pi.add_apply, hx, Finset.sum_insert hi]

def unitFn (μ : Measure X) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (1 : ℝ)).toLp (fun _ => 1)

lemma risk_eq {f : X → ℝ} {φ : P → X → ℝ} (hf : MemLp f 2 μ)
    (hφ : ∀ p, MemLp (φ p) 2 μ) (h : ℕ) :
    risk μ f φ h = best (hf.toLp f) (realizations (unitFn μ) (fun p => (hφ p).toLp (φ p)) h) := by
  let D := fun p => (hφ p).toLp (φ p)
  have loss (c : ℝ) (v : Fin h → ℝ) (p : Fin h → P) :
      (∫ x, (c + ∑ i, v i * φ (p i) x - f x)^2 ∂μ) =
        ‖hf.toLp f - (c • unitFn μ + ∑ i, v i • D (p i))‖^2 := by
    let R := fun i => v i • D (p i)
    have hR : ∀ᵐ x ∂μ, ∀ i, R i x = v i * φ (p i) x := by
      apply eventually_all.mpr
      intro i
      filter_upwards [Lp.coeFn_smul (v i) (D (p i)), (hφ (p i)).coeFn_toLp] with x hx he
      simp only [R, hx, Pi.smul_apply, smul_eq_mul, D, he]
    have h1 : ⇑(unitFn μ) =ᵐ[μ] fun _ => (1 : ℝ) :=
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (c • unitFn μ + ∑ i, R i),
      Lp.coeFn_add (c • unitFn μ) (∑ i, R i), Lp.coeFn_smul c (unitFn μ), h1,
      hf.coeFn_toLp, sum_ae R, hR] with x hs ha hc ho ht hu hv
    change (c + ∑ i, v i * φ (p i) x - f x)^2 =
      ⟪(hf.toLp f - (c • unitFn μ + ∑ i, R i)) x, (hf.toLp f - (c • unitFn μ + ∑ i, R i)) x⟫_ℝ
    simp only [Real.inner_apply, hs, Pi.sub_apply, ha, Pi.add_apply, hc, Pi.smul_apply,
      smul_eq_mul, ho, ht, hu, hv]
    ring
  unfold risk best
  congr 1
  ext z
  constructor
  · rintro ⟨c,v,p,rfl⟩
    exact ⟨_, ⟨c,v,p,rfl⟩, (loss c v p).symm⟩
  · rintro ⟨_,⟨c,v,p,rfl⟩,rfl⟩
    exact ⟨c,v,p,(loss c v p).symm⟩

omit [IsFiniteMeasure μ] in
lemma can_extend (one : Lp ℝ 2 μ) (D : P → Lp ℝ 2 μ) (h : ℕ) :
    ∀ g ∈ realizations one D h, ∀ x ∈ range D, ∀ t : ℝ,
      g + t • x ∈ realizations one D (h+1) := by
  rintro _ ⟨c,v,p,rfl⟩ _ ⟨y,rfl⟩ t
  refine ⟨c, Fin.cons t v, Fin.cons y p, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  abel

omit [IsFiniteMeasure μ] in
lemma can_scale (one : Lp ℝ 2 μ) (D : P → Lp ℝ 2 μ) (h : ℕ) :
    ∀ g ∈ realizations one D h, ∀ t : ℝ, t • g ∈ realizations one D h := by
  rintro _ ⟨c,v,p,rfl⟩ t
  exact ⟨t*c,fun i => t*v i,p,by simp only [smul_add, Finset.smul_sum, smul_smul]⟩

theorem network_errors [Nonempty P] {f : X → ℝ} {φ : P → X → ℝ} (hf : MemLp f 2 μ)
    (hφ : ∀ p, MemLp (φ p) 2 μ) (hd : Discriminatory μ φ) :
    (∀ h, 0 ≤ risk μ f φ h) ∧ Antitone (risk μ f φ) ∧
    ∀ h, 0 < risk μ f φ h → risk μ f φ (h+1) < risk μ f φ h := by
  let D := fun p => (hφ p).toLp (φ p)
  let A := realizations (unitFn μ) D
  obtain ⟨p⟩ := ‹Nonempty P›
  have hn (h) : (A h).Nonempty := ⟨_, 0, fun _ => 0, fun _ => p, rfl⟩
  have hi (h) : A h ⊆ A (h+1) := by
    intro g hg
    simpa using can_extend (unitFn μ) D h g hg (D p) (mem_range_self p) 0
  refine ⟨fun h => ?_, antitone_nat_of_succ_le (fun h => ?_), fun h => ?_⟩
  · rw [risk_eq hf hφ]
    exact best_nonneg _ (hn h)
  · rw [risk_eq hf hφ, risk_eq hf hφ]
    apply le_csInf ((hn h).image _)
    rintro _ ⟨g,hg,rfl⟩
    exact best_le _ (hi h hg)
  · rw [risk_eq hf hφ, risk_eq hf hφ]
    exact strict_best _ (hn h) (hi h) (can_scale _ _ h)
      (can_extend _ _ h) (dense_of_disc hφ hd)

lemma below_cutoff {I : ℕ → ℝ} (hn : ∀ h, 0 ≤ I h) (ha : Antitone I) (h : ℕ) :
    (h : WithTop ℕ) < cutoff I ↔ 0 < I h := by
  constructor
  · intro ht
    by_contra! he
    have hz := le_antisymm he (hn h)
    exact (not_le.mpr ht) (sInf_le (mem_insert_of_mem _ ⟨h,hz,rfl⟩))
  · intro hp
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self h)) (le_sInf ?_)
    rintro x (rfl | ⟨n,hn',rfl⟩)
    · exact le_top
    apply WithTop.coe_le_coe.mpr
    by_contra! he
    exact (lt_irrefl (0 : ℝ)) ((hp.trans_le (ha (Nat.le_of_lt_succ he))).trans_eq hn')
end Networks

section Box
abbrev Box (d : ℕ) (a b : ℝ) := Fin d → Set.Icc a b
abbrev Param (d : ℕ) := (Fin d → ℝ) × ℝ
variable {d : ℕ} {a b : ℝ}

def ridge (σ : ℝ → ℝ) (p : Param d) (x : Box d a b) : ℝ :=
  σ ((∑ j, p.1 j * (x j : ℝ)) + p.2)

def LocBdd (σ : ℝ → ℝ) : Prop := ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖σ y‖ ≤ C

lemma bounded_compact {σ : ℝ → ℝ} (hl : LocBdd σ) {s : Set ℝ} (hs : IsCompact s) :
    ∃ C : ℝ, ∀ y ∈ s, ‖σ y‖ ≤ C := by
  refine hs.induction_on (p := fun t => ∃ C : ℝ, ∀ y ∈ t, ‖σ y‖ ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro s t hst ⟨C,hC⟩
    exact ⟨C, fun y hy => hC y (hst hy)⟩
  · rintro s t ⟨C,hC⟩ ⟨K,hK⟩
    refine ⟨max C K, ?_⟩
    rintro y (hy|hy)
    · exact (hC y hy).trans (le_max_left _ _)
    · exact (hK y hy).trans (le_max_right _ _)
  · intro x _
    obtain ⟨C,hC⟩ := hl x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun _ h => h⟩

lemma ridge_mem (μ : Measure (Box d a b)) [IsFiniteMeasure μ] {σ : ℝ → ℝ}
    (hm : Measurable σ) (hl : LocBdd σ) (p : Param d) :
    MemLp (ridge σ p) 2 μ := by
  let L := fun x : Box d a b => (∑ j, p.1 j * (x j : ℝ)) + p.2
  have hc : Continuous L := by unfold L; fun_prop
  obtain ⟨C,hC⟩ := bounded_compact hl (isCompact_univ.image hc)
  exact MemLp.of_bound (hm.comp hc.measurable).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC (L x) (mem_image_of_mem _ (mem_univ x)))

/-- Q1 on the product of closed real intervals. This also works for d = 0. -/
theorem question_one (μ : Measure (Box d a b)) [IsFiniteMeasure μ] (f : Box d a b → ℝ)
    (hf : Measurable f) (hb : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    (σ : ℝ → ℝ) (hm : Measurable σ) (hl : LocBdd σ)
    (hd : Discriminatory μ (ridge σ)) (h : ℕ) :
    let I := risk μ f (ridge σ)
    ((h : WithTop ℕ) < cutoff I ↔ 0 < I h) ∧
    ((h : WithTop ℕ) < cutoff I → I (h+1) < I h) := by
  obtain ⟨M,hM⟩ := hb
  have hf2 : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)
  obtain ⟨hn,ha,hs⟩ := network_errors hf2 (ridge_mem μ hm hl) hd
  exact ⟨below_cutoff hn ha h, fun he => hs h ((below_cutoff hn ha h).mp he)⟩

/-- In Setting 3.1 the squared risks are finite real integrals.
The two constant outputs 0 and 1 already force finiteness of the measure. -/
lemma finite_from_constants (μ : Measure (Box d a b)) (f : Box d a b → ℝ)
    (h0 : Integrable (fun x => ((0:ℝ) - f x)^2) μ)
    (h1 : Integrable (fun x => ((1:ℝ) - f x)^2) μ) : IsFiniteMeasure μ := by
  have hi : Integrable (fun _ : Box d a b => (1 : ℝ)) μ := by
    apply ((h0.add h1).add (h0.add h1)).mono' aestronglyMeasurable_const
    filter_upwards with x
    simp only [Pi.add_apply, norm_one]
    nlinarith [sq_nonneg (2*f x - 1)]
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem conjecture_3_13 (μ : Measure (Box d a b)) (f : Box d a b → ℝ)
    (hf : Measurable f) (hb : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    (h0 : Integrable (fun x => ((0:ℝ) - f x)^2) μ)
    (h1 : Integrable (fun x => ((1:ℝ) - f x)^2) μ)
    (σ : ℝ → ℝ) (hm : Measurable σ) (hl : LocBdd σ)
    (hd : Discriminatory μ (ridge σ)) (h : ℕ)
    (hh : (h : WithTop ℕ) < cutoff (risk μ f (ridge σ))) :
    risk μ f (ridge σ) (h+1) < risk μ f (ridge σ) h := by
  let _ := finite_from_constants μ f h0 h1
  exact (question_one μ f hf hb σ hm hl hd h).2 hh

end Box
end OP1239
#print axioms OP1239.strict_best
#print axioms OP1239.dense_of_disc
#print axioms OP1239.risk_eq
#print axioms OP1239.network_errors
#print axioms OP1239.below_cutoff
#print axioms OP1239.question_one

#print axioms OP1239.finite_from_constants
#print axioms OP1239.conjecture_3_13
