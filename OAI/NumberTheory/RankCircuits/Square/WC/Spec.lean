-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Red
public import OAI.NumberTheory.RankCircuits.Square.WC.GraphOver

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {d : W.Bundle R R'}

/-- Specialisation of a map: prime in domain; reduced graph is the graph. -/
structure Spec (a : W.Bundle X X') (b : W.Bundle Y Y') (p : HPrime)
    (f : X ⟶ₕ Y) (f' : X' p ⟶ₕ Y' p) : Prop where
  mem : p ∈ t.primes
  graph : (a ×ᵥ b).red p f.graph = f'.graph

theorem Spec.unique {f f' g'} (hf : a.Spec b p f f') (hg : a.Spec b p f g') : f' = g' :=
  Hom.graph_injective (hf.graph.symm.trans hg.graph)

theorem Spec.congr {f g f' g'} (hf : a.Spec b p f f')
    (h : f = g) (h' : f' = g') : a.Spec b p g g' := by rwa [← h,← h']

variable [W.Sound]

namespace Spec

theorem of_le {f f'} (hp : p ∈ t.primes)
    (h : (a ×ᵥ b).red p f.graph ≤ f'.graph) : a.Spec b p f f' :=
  ⟨hp, Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp, Hom.dim_graph, Hom.dim_graph, a.dim_hot hp])⟩

theorem of_ge {f f'} (hp : p ∈ t.primes)
    (h : f'.graph ≤ (a ×ᵥ b).red p f.graph) : a.Spec b p f f' :=
  ⟨hp, (Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp, Hom.dim_graph, Hom.dim_graph,
    a.dim_hot hp])).symm⟩

/-- Equations tested using structural arrows. -/
theorem pull {f f'} (hf : b.Spec c p f f') {g g' h h'}
    (hg : a.Arrow b g g') (hh : a.Arrow c h h')
    {U : X.Sub} (e : ∀ x : X.El ⊤, x ∈ₕ U → f (g x) = h x)
    {s : Obs G} (x : (X' p).El s) (hx : x ∈ₕ a.red p U) :
    f' (g' p x) = h' p x := by
  have e₀ : (g.pair h).image U ≤ f.graph := Hom.image_le_iff.mpr (by simpa)
  simpa [hf.graph] using Hom.map_mem ((hg.pair hh).red_maps hf.mem e₀) hx

theorem pair {f f' g g'} (hf : a.Spec b p f f') (hg : a.Spec c p g g') :
    a.Spec (b ×ᵥ c) p (f.pair g) (f'.pair g') := by
  apply of_le hf.mem
  intro s x hx
  simp [El.ext_iff]
  constructor
  · simpa using hf.pull (a.arrow_fst (b ×ᵥ c))
      ((b.arrow_fst c).comp (a.arrow_snd (b ×ᵥ c))) (by simp +contextual [El.ext_iff]) x hx
  · simpa using hg.pull (a.arrow_fst (b ×ᵥ c))
      ((b.arrow_snd c).comp (a.arrow_snd (b ×ᵥ c))) (by simp +contextual [El.ext_iff]) x hx

@[elab_without_expected_type]
theorem comp_arrow {f f' g g'} (hg : b.Spec c p g g') (hf : a.Arrow b f f') :
    a.Spec c p (g.comp f) (g'.comp (f' p)) := by
  apply of_le hg.mem
  intro s x hx
  simpa using hg.pull (hf.comp (a.arrow_fst c)) (a.arrow_snd c) (by simp) x hx

theorem prod {f f' g g'} (hf : a.Spec b p f f') (hg : c.Spec d p g g') :
    (a ×ᵥ c).Spec (b ×ᵥ d) p (f.prod g) (f'.prod g') :=
  (hf.comp_arrow (a.arrow_fst c)).pair (hg.comp_arrow (a.arrow_snd c))

theorem graphOver {f f'} (hf : a.Spec b p f f') (U : X.Sub) :
    (a ×ᵥ b).red p (f.graphOver U) = f'.graphOver (a.red p U) := by
  apply Sub.eq_of_le_of_dim_ge
  · unfold Hom.graphOver
    rw [← hf.graph, ← b.red_top hf.mem, ← red_prod _ _ hf.mem]
    exact le_inf (red_mono _ hf.mem inf_le_left) (red_mono _ hf.mem inf_le_right)
  · simp [dim_red _ hf.mem]

theorem red_image {f f'} (hf : a.Spec b p f f') (U : X.Sub) :
    f'.image (a.red p U) ≤ b.red p (f.image U) := by
  simpa [hf.graphOver U] using (a.arrow_snd b).red hf.mem (f.graphOver U)

theorem red_maps {f f'} (hf : a.Spec b p f f')
    {U : X.Sub} {V : Y.Sub} (h : f.image U ≤ V) :
    f'.image (a.red p U) ≤ b.red p V :=
  (hf.red_image U).trans (b.red_mono hf.mem h)

end Spec

@[elab_without_expected_type]
theorem Arrow.spec {f f'} (hf : a.Arrow b f f') (hp : p ∈ t.primes) :
    a.Spec b p f (f' p) := by
  apply Spec.of_ge hp
  have := (a.arrow_id.pair hf).red hp ⊤
  rwa [a.red_top hp, ← Hom.graphOver_eq_image, ← Hom.graphOver_eq_image,
    Hom.graphOver_top, Hom.graphOver_top] at this

theorem spec_id (a : W.Bundle X X') (hp : p ∈ t.primes) :
    a.Spec a p (Hom.id X) (Hom.id _) := a.arrow_id.spec hp

theorem Spec.comp {f f' g g'} (hg : b.Spec c p g g') (hf : a.Spec b p f f') :
    a.Spec c p (g.comp f) (g'.comp f') := by
  apply Spec.of_ge hf.mem
  rw [Hom.graph_comp_eq_image, Hom.graph_comp_eq_image, ← hf.graph]
  exact ((a.spec_id hf.mem).prod hg).red_image f.graph

section

variable (a b)

theorem spec_zero (hp : p ∈ t.primes) :
    a.Spec b p 0 0 :=
  (a.arrow_zero b).spec hp

theorem spec_fst (hp : p ∈ t.primes) :
    (a ×ᵥ b).Spec a p (Hom.fst ..) (Hom.fst ..) :=
  (a.arrow_fst b).spec hp

theorem spec_snd (hp : p ∈ t.primes) :
    (a ×ᵥ b).Spec b p (Hom.snd ..) (Hom.snd ..) :=
  (a.arrow_snd b).spec hp

theorem spec_inl (hp : p ∈ t.primes) :
    a.Spec (a ×ᵥ b) p (Hom.inl ..) (Hom.inl ..) :=
  (a.arrow_inl b).spec hp

theorem spec_inr (hp : p ∈ t.primes) :
    b.Spec (a ×ᵥ b) p (Hom.inr ..) (Hom.inr ..) :=
  (a.arrow_inr b).spec hp

theorem spec_swap (hp : p ∈ t.primes) :
    (a ×ᵥ b).Spec (b ×ᵥ a) p (Hom.swap ..) (Hom.swap ..) :=
  (a.arrow_swap b).spec hp

end

namespace Spec

theorem add {f f' g g'} (hf : a.Spec b p f f') (hg : a.Spec b p g g') :
    a.Spec b p (f+g) (f'+g') :=
  (b.arrow_plus.spec hf.mem).comp (hf.pair hg)

theorem neg {f f'} (hf : a.Spec b p f f') : a.Spec b p (-f) (-f') := by
  exact ((b.arrow_id.neg.spec hf.mem).comp hf).congr (by ext; simp) (by ext; simp)

theorem sub {f f' g g'} (hf : a.Spec b p f f') (hg : a.Spec b p g g') :
    a.Spec b p (f-g) (f'-g') := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem copair {f f' g g'} (hf : a.Spec c p f f') (hg : b.Spec c p g g') :
    (a ×ᵥ b).Spec c p (f.copair g) (f'.copair g') :=
  (hf.comp (a.spec_fst b hf.mem)).add (hg.comp (a.spec_snd b hf.mem))

theorem via_epi {g g' f f'} (hg : a.Spec b p g g')
    (hs : g'.Surjective)
    (h : a.Spec c p (f.comp g) (f'.comp g')) :
    b.Spec c p f f' := by
  apply of_ge h.mem
  intro s x hx
  obtain ⟨y,hy⟩ := hs x.fst
  have hh := (hg.pair h).red_maps
    (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff]; simp)
  rw [a.red_top h.mem] at hh
  simpa [hy, Hom.mem_graph.mp hx] using Hom.map_mem hh (x:=y) Sub.mem_top

theorem via_mono {g g' f f'} (hg : b.Spec c p g g')
    (hi : g'.Injective)
    (h : a.Spec c p (g.comp f) (g'.comp f')) :
    a.Spec b p f f' := by
  apply of_le h.mem
  intro s x hx
  have hh := Hom.map_mem (((a.spec_id h.mem).prod hg).red_image f.graph) hx
  rw [← Hom.graph_comp_eq_image,h.graph] at hh
  exact Hom.mem_graph.mpr (hi (by simpa using hh))

theorem inv {f f'} (hf : a.Spec b p f f') (h : f.Bijective) (h' : f'.Bijective) :
    b.Spec a p (f.inv h) (f'.inv h') := by
  apply hf.via_epi h'.2
  exact (a.spec_id hf.mem).congr (by ext; simp) (by ext; simp)

theorem red_eq {f f'} (hf : a.Spec b p f f') (hi : f'.Injective) (U : X.Sub) :
    b.red p (f.image U) = f'.image (a.red p U) := by
  symm
  refine Sub.eq_of_le_of_dim_ge (hf.red_image U) ?_
  rw [b.dim_red hf.mem, hi.dim_image, a.dim_red hf.mem]
  exact mul_le_mul_of_nonneg_left (f.dim_image_le U) (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := Scale.res G t.bar
                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                          let q6 := Tropic.Step.one q5
                                                          have q9 := fun (q7 : Tropic.Good q5 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q5 true true t.bar) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) t.bar) (And.left
                                                            (@Roof.bar_bounds G t)) (Tropic.Step.of_zero q5 t.bar true q7)
                                                          have q10 := Tropic.Step.cmp_link q5 (Scale.v t.r) t.bar q6 (And.right (@Roof.bar_bounds G t)) q9
                                                          let q11 := Scale.R.val q2
                                                          let q12 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q11
                                                          let q13 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => t.bar - q11) fun h => q6) (Tropic.fork q5 2 (fun h => q12)
                                                                                             (Tropic.fork q5 3 (fun h => q11) fun h => Scale.v G))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                            t.bar) (Tropic.fork q5 7 (fun h => Scale.v t.h) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Scale.v t.h)) fun h => Tropic.Step.zero q5))) }
                                                          have q14 := Tropic.spot_intro q5 q13 5 (Tropic.Step.cost q5 (Scale.v G)) 9 rfl rfl
                                                          have q15 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                                          have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                          have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Scale.v G) q6) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
                                                          let q18 := Tropic.Step.two q5
                                                          have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                                          have q20 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q13 4 (Scale.v G) 9 rfl rfl) _ _ q14 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q17) q19
                                                          have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q14 q16) _ q20
                                                          have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl))) _ q21
                                                          have q23 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                          have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 (Scale.v G) 9 rfl rfl) q17 q10 _ q22 q23
                                                          have q26 := Tropic.spot_intro q5 q13 7 (Scale.v t.h) 9 rfl rfl
                                                          have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.r) (Scale.v t.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                                                          have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q13 _ _ (@Tropic.Mag.ofOne q5 q13 _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl))) _ (@Tropic.Mag.plus q5 q13 _ _
                                                            (@Tropic.Mag.marked q5 q13 _ _ _ (@Tropic.spot_intro q5 q13 8 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))) _
                                                            (@Tropic.Mag.weak q5 q13 _ q18 _ _ q26 _ _ (@Tropic.spot_intro q5 q13 8 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q27) q19))
                                                          have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _ q26 q27 q10 _ q28 (@Tropic.checked q5 q13 _ 9 rfl rfl)
                                                          have q31 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) t.bar q6) => have q25 := (Tropic.Mag.joinOut _ _ _ _ q24 (@Tropic.Mag.forceOut q5 q13 _ _ q6 _
                                                            (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) q3 q10 _ (@Tropic.Mag.weak q5 q13 _ _ _ _ (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) q6 _
                                                            (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) (And.right (@Roof.bar_bounds G t)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q15)) (@Tropic.checked q5 q13 _ 9 rfl rfl)) :);
                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q29) :)
                                                          have q32 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q31)
                                                          have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (t.bar - q11)) (@Iff.refl _) q32
                                                          have q37 := fun (q35 : ¬Tropic.Good q5 true false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q5 true true t.bar) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) t.bar) (And.left
                                                            (@Roof.bar_bounds G t)) (Tropic.Step.sign_cover _ _ q35)
                                                          have q38 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 6 t.bar 9 rfl rfl) (Classical.byContradiction q37)
                                                          have q39 := Tropic.spot_intro q5 q13 0 (t.bar - q11) 9 rfl rfl
                                                          have q51 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q11))
                                                          have q62 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) q11 _
                                                            (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q11)))
                                                          have q63 := Tropic.spot_intro q5 q13 9 (Tropic.Step.zero q5) 9 rfl rfl
                                                          have q71 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                                          have q73 := fun (q1 : ¬0 ≤ q2) => have q43 := (fun (q42 : Tropic.Good q5 true false q11) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q42) :); have q45 := (fun
                                                            (q34 : ¬Tropic.Promo q5 true q11 (t.bar - q11)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 6)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))
                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q34) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q11 _ (@Tropic.Lin.radd q5 q13 _ _
                                                            (@Tropic.spot_intro q5 q13 0 _ 9 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q11))) _ q40 :);
                                                            (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q41 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
                                                            (Classical.byContradiction q45) :); have q49 := (fun (q47 : Tropic.Good q5 false false q11) => have q48 := (@Iff.mpr _ (Tropic.Good q5 true false q11) (@RTrop.le G 0 q2)
                                                            (Tropic.Step.of_zero q5 q11 false q47) :); (q1 q48 :) :); have q55 := (fun (q52 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q11) =>
                                                            have q53 := (Tropic.Step.of_zero q5 q11 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q11) q52) :); have q54 := (@Iff.mpr _ (Tropic.Good q5 true false q11) (@RTrop.le G 0 q2) q53 :);
                                                            (q1 q54 :) :); have q56 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr q51 q55) :); have q58 := (fun (q50 : ¬Tropic.Cmp q5 (Scale.v G) q6 q12) => @Iff.mp _ (¬¬Grow
                                                            (Scale.v G) 1 q12) (@Iff.refl _) q56 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _
                                                            (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) (Classical.byContradiction q58) q10 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q60 := (Tropic.Mag.weak _ _ _ q18 _ _
                                                            (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _ q39 q46 q49 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q10 :);
                                                            have q68 := (fun (q61 : ¬Tropic.Cmp q5 q18 q12 q11) => have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) q61 :);
                                                            have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q63 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q64 :);
                                                            (Tropic.Lin.finish q5 q13 false q12 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) q66 :) :);
                                                            have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) (Classical.byContradiction q68) q66
                                                            (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q70 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q60 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _
                                                            (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) q33 (Tropic.Step.cmp_link _ q18 _ _ q46 q49) _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                          exact Classical.byContradiction q73))

end Spec

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
