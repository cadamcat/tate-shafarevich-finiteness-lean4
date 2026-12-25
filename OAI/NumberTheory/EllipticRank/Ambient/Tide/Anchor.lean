-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Mast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

section
variable {G : Scale} {sigX : Sig G} {H : HX G sigX} {o : Obs G}
  {A B C D : sigX.Wire}

structure SpanIso (X : H.Zone A) (f : sigX.Arr A B) (Y : H.Zone B) : Prop where
  onto : X.image f = Y
  dim : Y.dim = X.dim

namespace SpanIso
variable {X : H.Zone A} {f : sigX.Arr A B} {Y : H.Zone B}
  (h : SpanIso X f Y)

include h

lemma act {x : H.Pin o A} (m : x ∈ₕ X) : H.act f x ∈ₕ Y := by
  rw [← h.onto]; exact Zone.act_mem_image _ m

lemma lift {y : H.Pin o B} (m : y ∈ₕ Y) : ∃ x, x ∈ₕ X ∧ H.act f x = y := by
  rw [← h.onto] at m; exact Zone.mem_image.mp m

lemma inj {x y : H.Pin o A} (m : x ∈ₕ X) (n : y ∈ₕ X)
    (e : H.act f x = H.act f y) : x = y := by
  have b : X.ker f = ⊥ := by
    have := X.dim_ker_add_image f
    rw [h.onto,h.dim] at this
    exact Zone.dim_eq_zero.mp (by simpa using this)
  have a : x-y ∈ₕ X.ker f :=
    Zone.mem_ker.mpr ⟨X.sub_mem m n, by simp [e]⟩
  rw [b,Zone.mem_bot] at a
  exact sub_eq_zero.mp a

lemma dim_image {U} (l : U ≤ X) : (U.image f).dim = U.dim :=
  Zone.dim_image_of_inj fun _ m e => h.inj (l m) X.zero_mem (by simp [e])

lemma mem {U} (l : U ≤ X) {x : H.Pin o A} (m : x ∈ₕ X) :
    H.act f x ∈ₕ U.image f ↔ x ∈ₕ U := by
  refine ⟨fun a => ?_,Zone.act_mem_image f⟩
  obtain ⟨y,n,e⟩ := Zone.mem_image.mp a
  exact h.inj (l n) m e ▸ n

lemma prod {U : H.Zone C} {g : sigX.Arr C D} {V : H.Zone D}
    (k : SpanIso U g V) : SpanIso (X.prod U) (f.prod g) (Y.prod V) := by
  constructor
  · rw [Zone.image_prod,h.onto,k.onto]
  · rw [Zone.dim_prod,Zone.dim_prod,h.dim,k.dim]

end SpanIso
end

namespace Run
variable (z : Run)

abbrev draws := z.pull.prod z.pull

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Master hot zone. -/
abbrev fleet (p : HPrime) := z.base.red₂ p (z.axis z.master)

lemma legal_fleet : Legal z.fleet := by unfold fleet; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ (base z) J) ‹Plot x›) (legal_auto (String z) J)) (legal_auto (axis z
  (Playhouse.master z.toPlayhouse)) J)

variable [z.Starry]

lemma sail_iso (p) {x} (hx : z.Size x) :
    SpanIso (z.flood p (z.sail x)) z.pull (z.base.red₂ p (z.axis x)) := by
  have h := z.tapped_axis hx
  rw [axis,h.redImage]
  exact ⟨rfl,(h.red p).dim⟩

lemma anchor (p) : SpanIso (z.flood p z.mast) z.pull (z.fleet p) :=
  z.sail_iso p z.size_master

lemma anchors (p) :
    SpanIso (z.flood p z.masts) z.draws ((z.fleet p).prod (z.fleet p)) := by
  rw [masts,z.flood_combine p z.aboard.toFeed z.aboard.toFeed]
  exact (z.anchor p).prod (z.anchor p)

lemma aboard_fleet (p) {x} (hx : z.Size x) :
    z.base.red₂ p (z.axis x) ≤ z.fleet p :=
  z.base.Q.red_mono _ (z.widen hx z.size_master (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Tropic.Step.two q4
                                                     let q6 := x - Playhouse.master z.toPlayhouse
                                                     let q7 := max q6 0
                                                     let q8 := Tropic.Op.sub q4 q7 q6
                                                     let q9 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q6) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h =>
                                                       Tropic.Op.sub q4 q7 (Tropic.Step.zero q4)) fun h => Tropic.Step.zero q4)) }
                                                     have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q7 11 rfl rfl)
                                                       (Tropic.Op.subRow q4 q7 q6)
                                                     have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 4 _ 11 rfl rfl) q7 _
                                                       (Tropic.spot_intro q4 q9 2 q7 11 rfl rfl) (@Tropic.Op.subRow q4 q7 _))
                                                     have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                     have q13 := Tropic.spot_intro q4 q9 4 (Tropic.Step.zero q4) 11 rfl rfl
                                                     have q14 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                     have q15 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q13 (Tropic.Step.of_zero _ _ false q14)
                                                     have q16 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 11 4)) q15
                                                     have q18 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q4 q9 3 _ 11 rfl rfl) (Tropic.Op.maxY q4 q6 (Tropic.Step.zero q4))
                                                     let q25 := Tropic.Step.one q4
                                                     have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                     have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q25) (@Iff.refl _) q27
                                                     have q29 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q25 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28)
                                                     have q52 := fun (q1 : ¬AlmostLE (Scale.v (G z)) x (Playhouse.master z.toPlayhouse)) => have q26 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v (G z)) q25 q7) => q1 (@Iff.mpr _ _
                                                       (@Iff.refl _) q24) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 :); have q37 := (fun (q31 : ¬Tropic.Good q4 false false q8) =>
                                                       have q32 := (Tropic.Op.maxComp q4 q6 (Tropic.Step.zero q4) q31 :); have q33 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (@Tropic.spot_intro q4 q9 3 _ 11 rfl rfl) q32 :);
                                                       have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q7 true _ _ q13 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 3))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q7 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 3 _ 11 rfl rfl) _ _ q13 q7 _
                                                       (Tropic.spot_intro q4 q9 2 q7 11 rfl rfl) (@Tropic.Op.subRow q4 q7 _))) _ q34 :); (Tropic.Lin.finish q4 q9 false q7 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.spot_intro q4 q9 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q35 0
                                                       (@Tropic.checked q4 q9 _ 11 rfl rfl) q30 :) :); have q39 := (fun (q23 : Tropic.Cmp q4 q5 q7 q8) => Tropic.Step.cmp_link _ _ _ _ q23 q30 (Classical.byContradiction q37) :);
                                                       have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 0 q8 11 rfl rfl) q39 :); have q44 := (fun (q21 : ¬Tropic.Cmp q4 q5 q7 q6) =>
                                                       have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 1 q6 11 rfl rfl) q21 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q22
                                                       (Tropic.Pack.spot (Nat.pow 11 0)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q7 _ (@Tropic.Lin.rzNeg q4 q9 _ q10)) _ q41 :);
                                                       (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q4 q9 2 q7 11 rfl rfl) _ q42 0 (@Tropic.checked q4 q9 _ 11 rfl rfl) q30 :) :); have q47 := (fun
                                                       (q20 : Tropic.Good q4 true false q6) => have q45 := (Tropic.Step.sign_zero _ _ q20 (@Iff.mp _ _ (@Tropic.Op.leSub q4 x _) (@And.right _ _ hx)) :); (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q44) q30 q45 :) :); have q49 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q8) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q4 q9 0 q8 11 rfl rfl) q2 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q17 (Tropic.Pack.spot (Nat.pow 11 3)) q18 :);
                                                       (Tropic.Lin.finish q4 q9 true q6 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot
                                                       (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q19) 0
                                                       (@Tropic.checked q4 q9 _ 11 rfl rfl) q47 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q30 :);
                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q50 (Classical.byContradiction q37) :)
                                                     exact Classical.byContradiction q52)))

end Run

end OAI.NumberTheory.EllipticRank.Casting
