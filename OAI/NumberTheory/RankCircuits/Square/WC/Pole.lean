-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable [C.Compact] [W.Graded]

@[elab_without_expected_type]
theorem Arrow.pole {f f'} (hf : a.Arrow b f f') (k : t.Speed := t.fast) :
    a.pole b f k =ₐ[t.h.v] 0 := by
  have h := (a.arrow_id.pair hf).d_image (a.arrow_fst b) (by ext; simp) ⊤ k
  rw [← Hom.graphOver_eq_image,Hom.graphOver_top,d_top _ k] at h
  unfold Bundle.pole
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (vol a k - d (Bundle.prod a b) f.graph k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - 0
   let q7 := Scale.R.val (d (Bundle.prod a b) f.graph k)
   let q8 := q7 - Scale.R.val (vol a k)
   let q9 := Tropic.Step.one q5
   let q10 := Scale.R.val (vol a k) - q7
   let q11 := Tropic.Step.zero q5
   let q12 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q9) fun h => q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q10) fun h => q7) (Tropic.fork q5 5
     (fun h => Scale.R.val (vol a k)) fun h => q11)) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 q11 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q10 13 rfl rfl) (Tropic.Op.subRow q5 q10 q11)
   have q14 := Tropic.spot_intro q5 q12 5 (Scale.R.val (vol a k)) 13 rfl rfl
   have q15 := Tropic.Lin.radd q5 q12 q8 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q12 0 q8 13 rfl rfl) (Scale.R.val (vol a k)) (Tropic.Pack.spot (Nat.pow 13 5)) q14 q7 (Tropic.Pack.spot (Nat.pow 13 4))
     (Tropic.spot_intro q5 q12 4 q7 13 rfl rfl) (Tropic.Op.subRow q5 q7 (Scale.R.val (vol a k)))
   have q16 := Tropic.Lin.rzNeg q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 4 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl)
     (@Tropic.Op.subRow q5 _ q7))) _ q17
   have q19 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q12 6 q11 13 rfl rfl) rfl
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q9 q8) (@Iff.refl _) h
   have q32 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q34 := fun (q1 : ¬AlmostEq (Scale.v t.h) q2 0) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v t.h) q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
     (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q8) => have q20 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 0 q8 13 rfl rfl) q3 :);
     have q21 := (@Tropic.Lin.plus.{0} q5 q12 false q6 (Tropic.Pack.spot (Nat.pow 13 6)) q19 (Tropic.Pack.spot (Nat.pow 13 0)) q20 :); have q22 := (Tropic.Lin.plus q5 q12 false q6 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Lin.ofZero _ _ false q6 _ q18) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 0))) q21 :); (Tropic.Lin.finish q5 q12 false q6 true
     (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 0)))) q22 0 (@Tropic.checked q5 q12 _ 13 rfl rfl) q26 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 13 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q5 (Scale.v t.h)) :);
     have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q8 13 rfl rfl) (Classical.byContradiction q28) q26 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :);
     have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q9 13 rfl rfl) q25 q29 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :)
   exact Classical.byContradiction q34)

variable (a b c e)

theorem pole_id (k : t.Speed := t.fast) : a.pole a (Hom.id X) k =ₐ[t.h.v] 0 :=
  a.arrow_id.pole k

theorem pole_zero (k : t.Speed := t.fast) : a.pole b 0 k =ₐ[t.h.v] 0 :=
  (a.arrow_zero b).pole k

theorem pole_inverse (f : X ⟶ₕ Y) (g : Y ⟶ₕ X)
    (hfg : f.comp g = Hom.id _) (hgf : g.comp f = Hom.id _)
    (k : t.Speed := t.fast) :
    a.pole b f k - a.vol k =ₐ[t.h.v] b.pole a g k - b.vol k := by
  have h := (a.arrow_swap b).d_image (b.arrow_swap a) (by ext <;> simp) f.graph k
  have e : (Hom.swap ..).image f.graph = g.graph := by
    ext x
    simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,El.exists_pair,El.ext_iff]
    constructor
    · intro u
      rw [← u]
      simpa using Hom.congr hgf x.snd
    · intro u
      rw [← u]
      simpa using Hom.congr hfg x.fst
  rw [e] at h
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d (prod a b) f.graph k
   let q3 := Scale.R.val (vol a k - q2) - Scale.R.val (vol a k)
   let q4 := Scale.R.val (vol b k - d (prod b a) g.graph k) - Scale.R.val (vol b k)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := q3 - q4
   let q9 := Scale.R.val (d (prod b a) g.graph k)
   let q10 := q9 - Scale.R.val q2
   let q11 := Tropic.Step.one q7
   let q12 := Scale.R.val (vol a k) - Scale.R.val q2
   let q13 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q11) (Tropic.fork q7 2 (fun h => q8) (Tropic.fork q7 3 (fun h => q12) fun h => Scale.R.val q2)))
                                      (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Scale.R.val (vol a k)) (Tropic.fork q7 6 (fun h => q3) fun h => Scale.R.val (vol b k) - q9)) (Tropic.fork q7 8 (fun h => q9) (Tropic.fork q7 9 (fun h =>
     Scale.R.val (vol b k)) fun h => q4))) }
   have q14 := Tropic.spot_intro q7 q13 5 (Scale.R.val (vol a k)) 21 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 6 q3 21 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q7 q13 3 q12 21 rfl rfl) (Tropic.Op.subRow q7 q12 (Scale.R.val (vol a k)))
   have q16 := Tropic.spot_intro q7 q13 9 (Scale.R.val (vol b k)) 21 rfl rfl
   have q17 := Tropic.spot_intro q7 q13 7 (Scale.R.val (vol b k) - q9) 21 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q13 8 q9 21 rfl rfl) _ _ q16 (Tropic.Op.subRow q7 (Scale.R.val (vol b k)) q9)
   have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 21 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ q19
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 10 q4 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q3 21 rfl rfl) (Tropic.Op.subRow q7 q3 q4)
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (@Tropic.spot_intro q7 q13 0 q10 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 4 _ 21 rfl rfl) q9 _
     (Tropic.spot_intro q7 q13 8 q9 21 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q4 _ (@Tropic.spot_intro q7 q13 10 q4 21 rfl rfl) _ _ q16 _ _ q17 (@Tropic.Op.subRow q7 _ _))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
   have q29 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v t.h) q11 q10) (@Iff.refl _) h
   have q36 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q38 := fun (q1 : ¬AlmostEq (Scale.v t.h) q3 q4) => have q28 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v t.h) q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q29) :); have q32 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q10) => have q25 := (Tropic.Lin.ofSmall q7 q13 false q8 false q10 (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.spot_intro q7 q13 0 q10 21 rfl rfl) q5 :); have q26 := (Tropic.Lin.plus q7 q13 false q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
     (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) q24 (Tropic.Pack.spot (Nat.pow 21 0)) q25 :); (Tropic.Lin.finish q7 q13 false q8 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q7 _ 2 q8 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
     (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.spot
     (Nat.pow 21 0))) q26 0 (@Tropic.checked q7 q13 _ 21 rfl rfl) q30 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30 :); have q34 := (Tropic.Mag.weak q7 q13 (Scale.v t.h) (Scale.v t.h) q11
     (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q7 q13 1 q11 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q13 2 q8 21 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29)
     (Tropic.Mag.rootMark q7 (Scale.v t.h)) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q10 21 rfl rfl) (Classical.byContradiction q32) q30 (Tropic.Mag.twoMark q7
     (Scale.v t.h)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 21 rfl rfl) q29 q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :);
     (Tropic.Mag.finish _ _ q37 :)
   exact Classical.byContradiction q38)

theorem pole_inv (f : X ⟶ₕ Y) (hi : f.Bijective) (k : t.Speed := t.fast) :
    b.pole a (f.inv hi) k =ₐ[t.h.v] a.pole b f k + b.vol k - a.vol k := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole b a (Hom.inv f hi) k)
   let q3 := Scale.R.val (pole a b f k) + Scale.R.val (vol b k)
   let q4 := q3 - Scale.R.val (vol a k)
   have q9 := fun (q5 : El Y ⊤) => have q6 := (@Hom.comp_apply G κC C ⊤ Y X Y f (Hom.inv f hi) q5 :); have q7 := (@congrArg _ (El Y ⊤ → Prop) _ _ Eq (Eq.trans q6 (@Hom.apply_inv _ _ _ ⊤ _ _ _ hi q5)) :); have q8 := (Eq.trans (congr q7
     (@Hom.id_apply G κC C ⊤ Y q5)) (@eq_self (El Y ⊤) q5) :); (of_eq_true q8 :)
   have q15 := fun (q10 : El X ⊤) => have q11 := (@Hom.comp_apply G κC C ⊤ X Y X (Hom.inv f hi) f q10 :); have q12 := (Eq.trans q11 (@Hom.inv_apply _ _ _ ⊤ _ _ _ hi q10) :); have q13 := (congr (@congrArg _ (El X ⊤ → Prop) _ _ Eq q12)
     (@Hom.id_apply G κC C ⊤ X q10) :); (of_eq_true (Eq.trans q13 (@eq_self (El X ⊤) q10)) :)
   have q16 := @pole_inverse _ _ _ _ _ _ _ _ _ X' Y' a b qi1 qi2 _ _ (Hom.ext q9) (Hom.ext q15) k
   have q17 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q18 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q17 }
   let q19 := Tropic.Step.one q18
   let q20 := q2 - Scale.R.val (vol b k)
   let q21 := Scale.R.val (pole a b f k) - Scale.R.val (vol a k) - q20
   have q22 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v t.h) q19 q21) (@Iff.refl _) q16
   let q24 := q2 - q4
   let q25 : (Tropic.Basis q18) := { base := 21, env := Tropic.fork q18 4 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => q21) fun h => q19) (Tropic.fork q18 2 (fun h => q24) (Tropic.fork q18 3 (fun h => Scale.R.val (pole a b f k)) fun h =>
                                       Scale.R.val (vol b k)))) (Tropic.fork q18 7 (Tropic.fork q18 5 (fun h => q3) (Tropic.fork q18 6 (fun h => q4) fun h => Scale.R.val (vol a k))) (Tropic.fork q18 8 (fun h => q2) (Tropic.fork q18 9
     (fun h => Scale.R.val (pole a b f k) - Scale.R.val (vol a k)) fun h => q20))) }
   have q26 := Tropic.spot_intro q18 q25 7 (Scale.R.val (vol a k)) 21 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q25 6 q4 21 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro q18 q25 5 q3 21 rfl rfl) (Tropic.Op.subRow q18 q3 (Scale.R.val (vol a k)))
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q25 2 q24 21 rfl rfl) _ _ (Tropic.spot_intro q18 q25 6 q4 21 rfl rfl) _ _ (Tropic.spot_intro q18 q25 8 q2 21 rfl rfl) (Tropic.Op.subRow q18 q2 q4)
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 _ _ _ (@Tropic.spot_intro q18 _ 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q18 _ 4 _ 21 rfl rfl) q3 _ (@Tropic.spot_intro q18 _ 5 q3 21 rfl rfl) rfl) _ q29
   have q31 := Tropic.spot_intro q18 q25 4 (Scale.R.val (vol b k)) 21 rfl rfl
   have q32 := Tropic.Lin.radd q18 q25 q20 (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q18 q25 10 q20 21 rfl rfl) (Scale.R.val (vol b k)) (Tropic.Pack.spot (Nat.pow 21 4)) q31 q2 (Tropic.Pack.spot (Nat.pow 21 8))
     (Tropic.spot_intro q18 q25 8 q2 21 rfl rfl) (Tropic.Op.subRow q18 q2 (Scale.R.val (vol b k)))
   have q33 := Tropic.Lin.rzNeg q18 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q25 0 q21 21 rfl rfl) _ _ (Tropic.spot_intro q18 q25 10 q20 21 rfl rfl) _ _ (@Tropic.spot_intro q18 q25 9 _ 21 rfl rfl) (@Tropic.Op.subRow q18 _ q20)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q25 _ _ (@Tropic.spot_intro q18 q25 9 _ 21 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q18 q25 3 _ 21 rfl rfl) (@Tropic.Op.subRow q18 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q36 := Tropic.Lin.ofZero _ _ false q24 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q35)
   have q46 := fun (q1 : ¬AlmostEq (Scale.v t.h) q2 q4) => have q40 := (fun (q39 : ¬Tropic.Cmp q18 (Scale.v t.h) q19 q24) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40)
     (Tropic.Step.cmp_z _ _ _ _ q22) :); have q43 := (fun (q23 : ¬Tropic.Cmp q18 (Tropic.Step.two q18) q24 q21) => have q37 := (Tropic.Lin.ofSmall q18 q25 false q24 true q21 (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.spot_intro q18 q25 0 q21 21 rfl rfl) q23 :); have q38 := (Tropic.Lin.plus q18 q25 false q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
     (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 9))))))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q37 :); (Tropic.Lin.finish q18 q25 false q24 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q18 _ 2 q24 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0)))) q38 0 (@Tropic.checked q18 q25 _ 21 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q22 q44 _ (@Tropic.Mag.plus q18 q25 _ _ (@Tropic.Mag.weak q18 q25 _ _ q19 _ (@Tropic.spot_intro q18 q25 1 q19 21 rfl rfl) q24 _
     (Tropic.spot_intro q18 q25 2 q24 21 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q18 _)) _ (@Tropic.Mag.weak q18 q25 _ _ q24 _ (Tropic.spot_intro q18 q25 2 q24 21 rfl rfl) q21 _
     (Tropic.spot_intro q18 q25 0 q21 21 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q18 _))) (@Tropic.checked q18 q25 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :)
   exact Classical.byContradiction q46)

private def switch (X Y Z R : C.Obj) :
    (X ×ₕ Y) ×ₕ Z ×ₕ R ⟶ₕ (X ×ₕ Z) ×ₕ Y ×ₕ R :=
  ((Hom.fst ..).prod (Hom.fst ..)).pair ((Hom.snd ..).prod (Hom.snd ..))

omit [C.Compact] in
private theorem arrow_switch :
    ((a ×ᵥ b) ×ᵥ c ×ᵥ e).Arrow ((a ×ᵥ c) ×ᵥ b ×ᵥ e)
      (switch X Y Z R) (fun _ => switch ..) :=
  ((a.arrow_fst b).prod (c.arrow_fst e)).pair ((a.arrow_snd b).prod (c.arrow_snd e))

theorem pole_prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ R) (k : t.Speed := t.fast) :
    (a ×ᵥ c).pole (b ×ᵥ e) (f.prod g) k =ₐ[t.h.v] a.pole b f k + c.pole e g k := by
  have h := (arrow_switch a b c e).d_image (arrow_switch a c b e)
    (by ext; simp [switch]) (f.graph.prod g.graph) k
  have eh : (switch ..).image (f.graph.prod g.graph) = (f.prod g).graph := by
    ext
    simp [switch,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,El.exists_pair,El.ext_iff]
  rw [eh] at h
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.v t.h
   let q3 := d (prod (prod a c) (prod b e)) (Hom.prod f g).graph k
   let q4 := Scale.R.val (vol (prod a c) k - q3)
   let q5 := Scale.R.val (vol a k - d (prod a b) f.graph k) + Scale.R.val (vol c k - d (prod c e) g.graph k)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.two q8
   let q10 := q4 - q5
   let q11 := Scale.R.val (d (prod (prod a b) (prod c e)) (Sub.prod f.graph g.graph) k)
   let q12 := Scale.R.val (d (prod a b) f.graph k)
   let q13 := q11 - (q12 + Scale.R.val (d (prod c e) g.graph k))
   let q14 := Tropic.Step.one q8
   let q15 := Scale.R.val (vol (prod a c) k)
   let q16 := Scale.R.val q3
   let q17 := q16 - q11
   let q18 := Scale.R.val (vol a k) + Scale.R.val (vol c k)
   let q19 := q15 - q18
   let q20 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => q14) (Tropic.fork q8 2 (fun h => q10) fun h => q15 - q16)) (Tropic.fork q8 5
                                      (Tropic.fork q8 4 (fun h => q16) fun h => q15) (Tropic.fork q8 6 (fun h => Scale.R.val (vol a k) - q12) (Tropic.fork q8 7 (fun h => q12) fun h => Scale.R.val (vol a k))))) (Tropic.fork q8 12
     (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => Scale.R.val (vol c k) - Scale.R.val (d (prod c e) g.graph k)) fun h => Scale.R.val (d (prod c e) g.graph k)) (Tropic.fork q8 11 (fun h => Scale.R.val (vol c k)) fun h => q5))
     (Tropic.fork q8 14 (Tropic.fork q8 13 (fun h => q17) fun h => q11) (Tropic.fork q8 15 (fun h => q18) (Tropic.fork q8 16 (fun h => q19) fun h => q12 + Scale.R.val (d (prod c e) g.graph k))))) }
   have q21 := Tropic.spot_intro q8 q20 3 (q15 - q16) 35 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q20 4 q16 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q15 35 rfl rfl) (Tropic.Op.subRow q8 q15 q16)
   have q23 := Tropic.spot_intro q8 q20 8 (Scale.R.val (vol a k)) 35 rfl rfl
   have q24 := Tropic.spot_intro q8 q20 6 (Scale.R.val (vol a k) - q12) 35 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q20 7 q12 35 rfl rfl) _ _ q23 (Tropic.Op.subRow q8 (Scale.R.val (vol a k)) q12)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ q24 _ _ (@Tropic.spot_intro q8 q20 9 _ 35 rfl rfl) q5 _ (@Tropic.spot_intro q8 q20 12 q5 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q8 q20 _
     (@Tropic.Lin.radd q8 q20 q10 _ (@Tropic.spot_intro q8 q20 2 q10 35 rfl rfl) q5 _ (@Tropic.spot_intro q8 q20 12 q5 35 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q5)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 10 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 11 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ q27
   have q29 := Tropic.spot_intro q8 q20 11 (Scale.R.val (vol c k)) 35 rfl rfl
   have q30 := Tropic.Lin.radd _ _ _ _ q23 _ _ q29 _ _ (Tropic.spot_intro q8 q20 15 q18 35 rfl rfl) rfl
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q17 _ (@Tropic.spot_intro q8 q20 13 q17 35 rfl rfl) q11 _ (@Tropic.spot_intro q8 q20 14 q11 35 rfl rfl) q16 _
     (Tropic.spot_intro q8 q20 4 q16 35 rfl rfl) (@Tropic.Op.subRow q8 q16 q11))) _ q30
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 16 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q18 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q15 35 rfl rfl) (Tropic.Op.subRow q8 q15 q18)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q12 _ (Tropic.spot_intro q8 q20 7 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 10 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q8 q20 17 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q13 _ (@Tropic.spot_intro q8 q20 0 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 17 _ 35 rfl rfl) q11 _
     (@Tropic.spot_intro q8 q20 14 q11 35 rfl rfl) (@Tropic.Op.subRow q8 q11 _)))
   have q34 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28) _ q34
   have q39 := @d_prod _ _ _ _ _ _ _ (Obj.prod X Y) (Obj.prod Z R) (fun p => Obj.prod (X' p) (Y' p)) (fun p => Obj.prod (Z' p) (R' p)) qi1 qi2 (prod a b) (prod c e) f.graph g.graph k
   have q40 := @Iff.mp _ (¬Tropic.Cmp q8 q2 q14 q13) (@Iff.refl _) q39
   have q42 := @Iff.mp _ (¬Tropic.Cmp q8 q2 q14 q17) (@Iff.refl _) h
   have q45 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) 35 rfl rfl
   have q60 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) 35 rfl rfl
   have q62 := fun (q1 : ¬AlmostEq q2 q4 q5) => have q38 := (fun (q37 : ¬Tropic.Cmp q8 q2 q14 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q41 := (Tropic.Step.cmp_link q8 q2 q14 q10 (Classical.byContradiction q38)
     (Tropic.Step.cmp_z _ _ _ _ q40) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q10 35 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q40)
     (Tropic.Mag.rootMark q8 q2) :); have q47 := (fun (q36 : Tropic.Cmp q8 q9 q10 q17) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 13 q17 35 rfl rfl) q36 q41
     (Tropic.Mag.twoMark q8 q2) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 13 q17 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q14 35 rfl rfl) q42 (Tropic.Step.cmp_link _ _ _ _ q36 q41) _
     (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofSmall q8 q20 false q10 false q17 (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q8 q20 13 q17 35 rfl rfl) q47 :);
     have q49 := (Tropic.Lin.plus q8 q20 false q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot
     (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
     (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))))) (Tropic.Lin.ofZero _ _ false q10 _ q35) (Tropic.Pack.spot (Nat.pow 35 13)) q48 :); have q52 := (fun (q50 : Tropic.Cmp q8 q9 q10 q19) =>
     Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q20 q2 q2 q19 _ (Tropic.spot_intro q8 q20 16 q19 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q20 1 q14 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@vol_prod G κC C κH H t W X Z X' Z' qi1 qi2 a c k)) (@Tropic.Step.cmp_link q8 q9 q10 q19 q50 q41) _ (@Tropic.Mag.plus q8 q20 q2 _ q43 _ (@Tropic.Mag.weak q8 q20 q2 q9 q10 _ (Tropic.spot_intro q8 q20 2 q10 35 rfl rfl) q19 _
     (Tropic.spot_intro q8 q20 16 q19 35 rfl rfl) q50 q41 (Tropic.Mag.twoMark q8 q2))) (@Tropic.checked q8 q20 _ 35 rfl rfl)) :); have q53 := (Tropic.Lin.ofSmall q8 q20 false q10 true q19 (Tropic.Pack.spot (Nat.pow 35 16))
     (Tropic.spot_intro q8 q20 16 q19 35 rfl rfl) q52 :); have q57 := (fun (q6 : ¬Tropic.Cmp q8 q9 q10 q13) => have q54 := (Tropic.Lin.ofSmall q8 q20 false q10 false q13 (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.spot_intro q8 q20 0 q13 35 rfl rfl) q6 :); have q55 := (Tropic.Lin.plus q8 q20 false q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q53 (Tropic.Pack.spot (Nat.pow 35 0)) q54 :);
     (Tropic.Lin.finish q8 q20 false q10 true (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro q8 _ 2 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
     (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
     (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))))) (Tropic.Pack.spot (Nat.pow 35 13)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q55) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q41 :) :);
     have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q41 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q13 35 rfl rfl)
     (Classical.byContradiction q57) q41 (Tropic.Mag.twoMark q8 q2) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q14 35 rfl rfl) q40 q58 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q59) q60 :); (Tropic.Mag.finish _ _ q61 :)
   exact Classical.byContradiction q62)

theorem pole_comp (f : X ⟶ₕ Y) (g : Y ⟶ₕ Z) (k : t.Speed := t.fast) :
    a.pole c (g.comp f) k ≤ₐ[t.h.v] a.pole b f k + b.pole c g k := by
  have h := (a ×ᵥ b).push_d (a ×ᵥ c) ((Hom.id X).prod g) f.graph k
  have he : f.graph ⊓ ((Hom.id X).prod g).ker = ⊥ := by
    ext x
    by_cases hx : x.fst = 0
    · by_cases hy : x.snd = 0
      · simp [El.ext_iff,hx,hy]
      · simp [El.ext_iff,hx,hy, Ne.symm hy]
    · simp [El.ext_iff,hx]
  rw [← Hom.graph_comp_eq_image,he,d_bot _ k] at h
  have eq := a.pole_prod a b c (Hom.id X) g k
  have zero := a.pole_id k
  unfold pole at h eq zero ⊢
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := vol a k
   let q3 := Scale.R.val (q2 - d (prod a c) (Hom.comp g f).graph k)
   let q4 := Scale.R.val (vol b k - d (prod b c) g.graph k)
   let q5 := Scale.R.val (q2 - d (prod a b) f.graph k) + q4
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := q3 - q5
   let q10 := max q9 0
   let q11 := Tropic.Step.zero q8
   let q12 := Tropic.Op.sub q8 q10 q11
   let q13 := Scale.R.val (q2 - d (prod a a) (Hom.id X).graph k)
   let q14 := q13 - 0
   let q15 := Scale.R.val (d (prod a b) f.graph k)
   let q16 := Tropic.Step.one q8
   let q17 := Scale.R.val (vol (prod a b) k - d (prod (prod a b) (prod a c)) (Hom.prod (Hom.id X) g).graph k)
   let q18 := @Tropic.Basis.mk q8 47 (@Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q14) fun h => q16) (Tropic.fork q8 2 (fun h => q10) (Tropic.fork q8 3 (fun h => q12) fun h =>
     Scale.R.val q2 - Scale.R.val (d (prod a c) (Hom.comp g f).graph k)))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => Scale.R.val (d (prod a c) (Hom.comp g f).graph k)) (Tropic.fork q8 6 (fun h => Scale.R.val q2) fun h =>
     Scale.R.val q2 - q15)) (Tropic.fork q8 8 (fun h => q15) (Tropic.fork q8 9 (fun h => Scale.R.val (vol b k) - Scale.R.val (d (prod b c) g.graph k)) fun h => q5)))) (@Tropic.fork q8 16 (@Tropic.fork q8 13 (Tropic.fork q8 11 (fun h => q9)
     (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 q10 q9) fun h => q11)) (@Tropic.fork q8 14 (fun (x44 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (d (prod a c)
     (Hom.comp g f).graph k))) (@Tropic.fork q8 15 (fun h => Scale.R.val (vol (prod a b) k) - Scale.R.val (d (prod (prod a b) (prod a c)) (Hom.prod (Hom.id X) g).graph k)) (fun (x44 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (d (prod a c) (Hom.comp g f).graph k))) q17)))) (@Tropic.fork q8 19
     (@Tropic.fork q8 17 (fun (x44 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (d (prod a c) (Hom.comp g f).graph k))) q17)) (@Tropic.fork q8 18 (fun (x44 : ℕ) => @Tropic.Op.sub q8 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (d (prod a c) (Hom.comp g f).graph k))) q17)) 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (d (prod a c) (Hom.comp g f).graph k))) q17))) (fun (x44 : ℕ) => @max (NSA.Obj.El
     (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (d (prod a c) (Hom.comp g f).graph k))) q17)) 0))) (Tropic.fork q8 20 (fun h => Scale.R.val q2 - Scale.R.val (d (prod a a) (Hom.id X).graph k)) (Tropic.fork q8 21
     (fun h => q13 + q4) fun h => q17 - (q13 + q4))))))
   have q19 := Tropic.spot_intro q8 q18 7 (Scale.R.val q2 - q15) 47 rfl rfl
   have q20 := Tropic.spot_intro q8 q18 6 (Scale.R.val q2) 47 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q18 8 q15 47 rfl rfl) _ _ q20 (Tropic.Op.subRow q8 (Scale.R.val q2) q15)
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q18 _ _ q19 _ _ (@Tropic.spot_intro q8 q18 9 _ 47 rfl rfl) q5 _ (@Tropic.spot_intro q8 q18 10 q5 47 rfl rfl) rfl)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 4 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 6 _ 47 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 12 _ 47 rfl rfl) q9 _ (@Tropic.spot_intro q8 q18 11 q9 47 rfl rfl) q10 _ (@Tropic.spot_intro q8 q18 2 q10 47 rfl rfl)
     (@Tropic.Op.subRow q8 q10 q9)) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q12 _ (@Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) q11 _ (@Tropic.spot_intro q8 q18 13 q11 47 rfl rfl) q10 _
     (@Tropic.spot_intro q8 q18 2 q10 47 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q9 _ (@Tropic.spot_intro q8 q18 11 q9 47 rfl rfl) q5 _ (@Tropic.spot_intro q8 q18 10 q5 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 4 _ 47 rfl rfl)
     (@Tropic.Op.subRow q8 _ q5))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 q11 _ (@Tropic.spot_intro q8 q18 13 q11 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 5 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 14 _ 47 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 14 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 15 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 16 _ 47 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q18 _ _
     (@Tropic.spot_intro q8 q18 17 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 16 _ 47 rfl rfl) q15 _ (Tropic.spot_intro q8 q18 8 q15 47 rfl rfl) (@Tropic.Op.subRow q8 q15 _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 18 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 17 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 19 _ 47 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 20 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 9 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 21 _ 47 rfl rfl) rfl)
   have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 22 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 21 _ 47 rfl rfl) _ _
     (@Tropic.spot_intro q8 q18 15 _ 47 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 q18 q14 _ (@Tropic.spot_intro q8 q18 0 q14 47 rfl rfl) q11 _ (@Tropic.spot_intro q8 q18 13 q11 47 rfl rfl) _ _
     (@Tropic.spot_intro q8 q18 20 _ 47 rfl rfl) (@Tropic.Op.subRow q8 _ q11)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
   have q30 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q11)
   have q31 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q18 13 q11 47 rfl rfl) q30
   let q34 := Tropic.Step.two q8
   have q35 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q12 _ (@Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) q11 _ (Tropic.spot_intro q8 q18 13 q11 47 rfl rfl) q10 _
     (Tropic.spot_intro q8 q18 2 q10 47 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
   have q36 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q18 13 q11 47 rfl rfl) rfl
   have q41 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v t.h) q16 q14) (@Iff.refl _) zero
   have q57 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q18 18 _ 47 rfl rfl) (@Tropic.Op.maxX q8 _ q11)
   have q76 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) 47 rfl rfl
   have q78 := fun (q1 : ¬AlmostLE (Scale.v t.h) q3 q5) => have q40 := (fun (q39 : ¬Tropic.Cmp q8 (Scale.v t.h) q16 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40)
     (Tropic.Step.cmp_z _ _ _ _ q41) :); have q44 := (fun (q33 : ¬Tropic.Cmp q8 q34 q10 q12) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) q33 :); have q38 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 47 13)) q36 (Tropic.Pack.spot (Nat.pow 47 3)) q37 :); (Tropic.Lin.finish q8 q18 false q10 false (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.spot_intro q8 q18 2 q10 47 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13))
     (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0 (@Tropic.checked q8 q18 _ 47 rfl rfl) q42 :) :); have q46 := (fun (q32 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q44) q42 (Tropic.Op.maxComp q8 q9 q11 q32) :); have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
     (@Tropic.spot_intro q8 q18 12 _ 47 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q48 :);
     have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q29) _ q49 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q16 47 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q10 47 rfl rfl)
     (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.rootMark q8 (Scale.v t.h)) :); have q55 := (fun (q51 : @Tropic.Promo q8 true q12 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
     (Scale.R.val (d (prod a c) (Hom.comp g f).graph k))) q17)) 0)) => have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q34 q10 _ (Tropic.spot_intro q8 q18 2 q10 47 rfl rfl) q12 _
     (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q18 _ q34 q12 _ (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) _ _
     (@Tropic.spot_intro q8 q18 19 _ 47 rfl rfl) (@Tropic.Step.promo_cmp q8 q12 _ _ q51) (@Tropic.Step.cmp_link q8 q34 q10 q12 (Classical.byContradiction q44) q42) (@Tropic.Mag.twoMark q8 _))) :);
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q18 19 _ 47 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q16 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q8 q34 q12 _
     (@Tropic.Step.promo_cmp q8 q12 _ _ q51) (@Tropic.Step.cmp_link q8 q34 q10 q12 (Classical.byContradiction q44) q42)) _ q53 (@Tropic.checked q8 q18 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :);
     have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q18 19 _ 47 rfl rfl) q55 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) q56 (Tropic.Pack.spot
     (Nat.pow 47 18)) q57 :); have q62 := (fun (q59 : Tropic.Promo q8 true q12 (q17 - (q13 + q4))) => have q60 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q34 q10 _
     (Tropic.spot_intro q8 q18 2 q10 47 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q18 _ q34 q12 _
     (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 22 _ 47 rfl rfl) (@Tropic.Step.promo_cmp q8 q12 _ _ q59) (@Tropic.Step.cmp_link q8 q34 q10 q12 (Classical.byContradiction q44) q42)
     (@Tropic.Mag.twoMark q8 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q18 22 _ 47 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q16 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) eq)
     (@Tropic.Step.cmp_link q8 q34 q12 _ (@Tropic.Step.promo_cmp q8 q12 _ _ q59) (@Tropic.Step.cmp_link q8 q34 q10 q12 (Classical.byContradiction q44) q42)) _ q60 (@Tropic.checked q8 q18 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :);
     have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q18 22 _ 47 rfl rfl) q62 :); have q70 := (fun (q67 : Tropic.Good q8 true true q12) => have q68 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q8 q9 q11) q67 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 q68 :) :); have q72 := (fun (q6 : ¬Tropic.Promo q8 true q12 q14) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q14 47 rfl rfl) q6 :);
     have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q50 _
     (Tropic.Lin.plus _ _ _ _ _ q58 _ q65) :); (Tropic.Lin.finish q8 q18 true q12 true (Tropic.Pack.spot (Nat.pow 47 3)) (@Tropic.spot_intro q8 _ 3 q12 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7))
     (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14))
     (Tropic.Pack.spot (Nat.pow 47 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))))) q66 0
     (@Tropic.checked q8 q18 _ 47 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 :);
     have q75 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q34 q10 _ (Tropic.spot_intro q8 q18 2 q10 47 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl)
     (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q18 _ q34 q12 _ (Tropic.spot_intro q8 q18 3 q12 47 rfl rfl) q14 _ (Tropic.spot_intro q8 q18 0 q14 47 rfl rfl) q73 q74
     (@Tropic.Mag.twoMark q8 _))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q14 47 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q16 47 rfl rfl) q41 (Tropic.Step.cmp_link _ q34 _ _ q73 q74) _ q75 q76 :);
     (Tropic.Mag.finish _ _ q77 :)
   exact Classical.byContradiction q78)

/-- Precomposition by a structural arrow. -/
theorem pole_after_arrow {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'}
    (hf : a.Arrow b f f') (g : Y ⟶ₕ Z) (k : t.Speed := t.fast) :
    a.pole c (g.comp f) k ≤ₐ[t.h.v] b.pole c g k := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole a c (Hom.comp g f) k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - Scale.R.val (pole b c g k)
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q5
   let q9 := Tropic.Op.sub q5 q7 q8
   let q10 := Scale.R.val (pole a b f k)
   let q11 := q10 - 0
   let q12 := Tropic.Step.one q5
   let q13 := Tropic.Op.sub q5 q7 q6
   let q14 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q12) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => q6)
                                      (Tropic.fork q5 5 (fun h => Scale.R.val (pole b c g k)) fun h => q2))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q13) (Tropic.fork q5 8 (fun h => q8) fun h => q10)) (Tropic.fork q5 11
     (Tropic.fork q5 10 (fun h => q10 + Scale.R.val (pole b c g k)) fun h => q2 - (q10 + Scale.R.val (pole b c g k))) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (max (q2 - (q10 + Scale.R.val (pole b c g k))) 0) (q2 - (q10 + Scale.R.val
     (pole b c g k)))) fun h => max (q2 - (q10 + Scale.R.val (pole b c g k))) 0))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 7 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q8 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
   have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 6 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q8 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 q10 27 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q10 _ (@Tropic.spot_intro q5 q14 9 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 27 rfl rfl) _ _
     (@Tropic.spot_intro q5 q14 10 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 10 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 6 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
   let q25 := Tropic.Step.two q5
   have q28 := @Arrow.pole _ _ _ _ _ _ _ _ _ _ _ _ _ qi1 qi2 _ _ hf k
   have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q12 q11) (@Iff.refl _) q28
   have q31 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q14 8 q8 27 rfl rfl) rfl
   have q35 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q50 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q14 12 _ 27 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
   have q62 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q64 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 (Scale.R.val (pole b c g k))) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v t.h) q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q37 := (fun (q24 : ¬Tropic.Cmp q5 q25 q7 q9) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) q24 :);
     have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q31 (Tropic.Pack.spot (Nat.pow 27 3)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q33 :);
     (Tropic.Lin.finish q5 q14 false q7 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q34 0 q35 q30 :) :); have q39 := (fun
     (q23 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 (Tropic.Op.maxComp q5 q6 q8 q23) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :);
     have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 7 q13 27 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q41 :);
     have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q5
     (Scale.v t.h)) :); have q47 := (fun (q43 : Tropic.Promo q5 true q9 (max (q2 - (q10 + Scale.R.val (pole b c g k))) 0)) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q25 q7 _
     (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q25 q9 _
     (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q43) (@Tropic.Step.cmp_link q5 q25 q7 q9 (Classical.byContradiction q37) q30) (@Tropic.Mag.twoMark q5 _))) :);
     have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_comp G κC C κH H t W X Y Z X' Y' Z' a b c qi1 qi2 f g k))
     (@Tropic.Step.cmp_link q5 q25 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q43) (@Tropic.Step.cmp_link q5 q25 q7 q9 (Classical.byContradiction q37) q30)) _ q45 (@Tropic.checked q5 q14 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
     have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) q47 :); have q56 := (fun (q53 : Tropic.Good q5 true true q9) => have q54 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q53 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 q54 :) :); have q58 := (fun (q3 : ¬Tropic.Promo q5 true q9 q11) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) q3 :);
     have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 13))) q48 _ q51 :); (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q5 _ 3 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q52) 0 (@Tropic.checked q5 q14 _ 27 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 :); have q61 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q25 q7 _
     (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q25 q9 _
     (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) q11 _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) q59 q60 (@Tropic.Mag.twoMark q5 _))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) q29 (Tropic.Step.cmp_link _ q25 _ _ q59 q60) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)

/-- Postcomposition by a structural arrow. -/
theorem pole_before_arrow {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {g g'}
    (hg : b.Arrow c g g') (f : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole c (g.comp f) k ≤ₐ[t.h.v] a.pole b f k := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole a c (Hom.comp g f) k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - Scale.R.val (pole a b f k)
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q5
   let q9 := Tropic.Op.sub q5 q7 q8
   let q10 := Scale.R.val (pole b c g k)
   let q11 := q10 - 0
   let q12 := Tropic.Step.one q5
   let q13 := Tropic.Op.sub q5 q7 q6
   let q14 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q12) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => q6)
                                      (Tropic.fork q5 5 (fun h => Scale.R.val (pole a b f k)) fun h => q2))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q13) (Tropic.fork q5 8 (fun h => q8) fun h => q10)) (Tropic.fork q5 11
     (Tropic.fork q5 10 (fun h => Scale.R.val (pole a b f k) + q10) fun h => q2 - (Scale.R.val (pole a b f k) + q10)) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (max (q2 - (Scale.R.val (pole a b f k) + q10)) 0) (q2 - (Scale.R.val
     (pole a b f k) + q10))) fun h => max (q2 - (Scale.R.val (pole a b f k) + q10)) 0))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 7 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q8 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
   have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 6 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q8 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 q10 27 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 5 _ 27 rfl rfl) q10 _ (@Tropic.spot_intro q5 q14 9 q10 27 rfl rfl) _ _
     (@Tropic.spot_intro q5 q14 10 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 10 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 6 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
   let q25 := Tropic.Step.two q5
   have q28 := @Arrow.pole _ _ _ _ _ _ _ _ _ _ _ _ _ qi1 qi2 _ _ hg k
   have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q12 q11) (@Iff.refl _) q28
   have q31 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q14 8 q8 27 rfl rfl) rfl
   have q35 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q50 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q14 12 _ 27 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
   have q62 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q64 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 (Scale.R.val (pole a b f k))) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v t.h) q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q37 := (fun (q24 : ¬Tropic.Cmp q5 q25 q7 q9) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) q24 :);
     have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q31 (Tropic.Pack.spot (Nat.pow 27 3)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q33 :);
     (Tropic.Lin.finish q5 q14 false q7 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q34 0 q35 q30 :) :); have q39 := (fun
     (q23 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 (Tropic.Op.maxComp q5 q6 q8 q23) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :);
     have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 7 q13 27 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q41 :);
     have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q5
     (Scale.v t.h)) :); have q47 := (fun (q43 : Tropic.Promo q5 true q9 (max (q2 - (Scale.R.val (pole a b f k) + q10)) 0)) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q25 q7 _
     (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q25 q9 _
     (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q43) (@Tropic.Step.cmp_link q5 q25 q7 q9 (Classical.byContradiction q37) q30) (@Tropic.Mag.twoMark q5 _))) :);
     have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_comp G κC C κH H t W X Y Z X' Y' Z' a b c qi1 qi2 f g k))
     (@Tropic.Step.cmp_link q5 q25 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q43) (@Tropic.Step.cmp_link q5 q25 q7 q9 (Classical.byContradiction q37) q30)) _ q45 (@Tropic.checked q5 q14 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
     have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) q47 :); have q56 := (fun (q53 : Tropic.Good q5 true true q9) => have q54 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q53 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 q54 :) :); have q58 := (fun (q3 : ¬Tropic.Promo q5 true q9 q11) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) q3 :);
     have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 13))) q48 _ q51 :); (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q5 _ 3 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q52) 0 (@Tropic.checked q5 q14 _ 27 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 :); have q61 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q25 q7 _
     (Tropic.spot_intro q5 q14 2 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q25 q9 _
     (Tropic.spot_intro q5 q14 3 q9 27 rfl rfl) q11 _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) q59 q60 (@Tropic.Mag.twoMark q5 _))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) q29 (Tropic.Step.cmp_link _ q25 _ _ q59 q60) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)

theorem pole_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (k : t.Speed := t.fast) :
    a.pole (b ×ᵥ c) (f.pair g) k ≤ₐ[t.h.v] a.pole b f k + a.pole c g k := by
  have e : f.pair g = (f.prod g).comp ((Hom.id X).pair (Hom.id X)) := by ext <;> simp
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole a (prod b c) (Hom.comp (Hom.prod f g) (Hom.pair (Hom.id X) (Hom.id X))) k)
   let q3 := Scale.R.val (pole a b f k) + Scale.R.val (pole a c g k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   let q8 := max q7 0
   let q9 := Tropic.Step.zero q6
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := Scale.R.val (pole (prod a a) (prod b c) (Hom.prod f g) k)
   let q12 := q11 - q3
   let q13 := Tropic.Step.one q6
   let q14 := Tropic.Op.sub q6 q8 q7
   let q15 := max (q2 - q11) 0
   let q16 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q13) fun h => q8)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q7)
                                      fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q14) fun h => q9)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q2 - q11) fun h => q11) (Tropic.fork q6 11
     (fun h => Tropic.Op.sub q6 q15 (q2 - q11)) fun h => q15))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 7 q14 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
   have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 25 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 25 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 6 q2 25 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q3))) _ q19
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q3 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 q11 25 rfl rfl) (Tropic.Op.subRow q6 q11 q3)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 9 _ 25 rfl rfl) q15 _ (@Tropic.spot_intro q6 q16 12 q15 25 rfl rfl)
     (@Tropic.Op.subRow q6 q15 _))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 25 rfl rfl) q11 _ (@Tropic.spot_intro q6 q16 10 q11 25 rfl rfl) q2 _ (@Tropic.spot_intro q6 q16 6 q2 25 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q11)) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
   have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
   have q26 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 8 q9 25 rfl rfl) q25
   let q29 := Tropic.Step.two q6
   have q32 := @pole_prod _ _ _ _ _ _ _ X Y X Z X' Y' X' Z' a b a c qi1 qi2 f g k
   have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q13 q12) (@Iff.refl _) q32
   have q35 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q16 8 q9 25 rfl rfl) rfl
   have q39 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have q48 := @arrow_id _ _ _ _ _ _ _ (@Graded.toSound _ _ _ _ _ _ _ qi2) X X' a
   have q49 := @Arrow.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Graded.toSound _ _ _ _ _ _ _ qi2) _ _ _ _ q48 q48
   have q50 := @pole_after_arrow _ _ _ _ _ _ _ _ _ (Obj.prod Y Z) _ _ (fun p => Obj.prod (Y' p) (Z' p)) (prod b c) qi1 qi2 _ _ _ _ q49 (Hom.prod f g) k
   have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q13 q15) (@Iff.refl _) q50
   have q60 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q16 11 _ 25 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
   have q72 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q74 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q3) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 (Scale.v t.h) q13 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
     (Tropic.Step.cmp_z _ _ _ _ q33) :); have q41 := (fun (q28 : ¬Tropic.Cmp q6 q29 q8 q10) => have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) q28 :); have q37 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 8)) q35 (Tropic.Pack.spot (Nat.pow 25 3)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q18)) _ q37 :); (Tropic.Lin.finish q6 q16 false q8 false
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q38 0 q39 q34 :) :); have q43 := (fun (q27 : ¬Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q34 (Tropic.Op.maxComp q6 q7 q9 q27) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (Tropic.spot_intro q6 q16 7 q14 25 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q45 :); have q52 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q34 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q13 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q33)
     (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q57 := (fun (q47 : Tropic.Promo q6 true q10 q15) => have q53 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q52 :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _
     (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q29 q8 _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) (Classical.byContradiction q41) q34 (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q16 _ q29 q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) q15 _ (Tropic.spot_intro q6 q16 12 q15 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) q52 (@Tropic.Mag.twoMark q6 _))) :);
     have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 12 q15 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q13 25 rfl rfl) q51 q53 _ q55 (@Tropic.checked q6 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :);
     have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 12 q15 25 rfl rfl) q57 :); have q67 := (fun (q64 : Tropic.Good q6 true true q10) => have q65 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q64 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q34 q65 :) :); have q69 := (fun (q4 : ¬Tropic.Promo q6 true q10 q12) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) q4 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q59 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12))) q58 _ q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q46) _ q62 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q6 _ 3 q10 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
     (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) q63 0 (@Tropic.checked q6 q16 _ 25 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Mag.plus _ _ _ _ q54 _
     (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q29 q8 _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) (Classical.byContradiction q41) q34 (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q16 _ q29 q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) q12 _ (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) q70 q52 (@Tropic.Mag.twoMark q6 _))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q13 25 rfl rfl) q33 (Tropic.Step.cmp_link _ q29 _ _ q70 q52) _ q71 q72 :); (Tropic.Mag.finish _ _ q73 :)
   exact Classical.byContradiction q74)

theorem pole_copair (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) (k : t.Speed := t.fast) :
    (a ×ᵥ b).pole c (f.copair g) k ≤ₐ[t.h.v] a.pole c f k + b.pole c g k := by
  have e : f.copair g = (Hom.plus _).comp (f.prod g) := by ext; simp
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole (prod a b) c (Hom.comp (Hom.plus Z) (Hom.prod f g)) k)
   let q3 := Scale.R.val (pole a c f k) + Scale.R.val (pole b c g k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   let q8 := max q7 0
   let q9 := Tropic.Step.zero q6
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := Scale.R.val (pole (prod a b) (prod c c) (Hom.prod f g) k)
   let q12 := q11 - q3
   let q13 := Tropic.Step.one q6
   let q14 := Tropic.Op.sub q6 q8 q7
   let q15 := max (q2 - q11) 0
   let q16 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q13) fun h => q8)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q7)
                                      fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q14) fun h => q9)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q2 - q11) fun h => q11) (Tropic.fork q6 11
     (fun h => Tropic.Op.sub q6 q15 (q2 - q11)) fun h => q15))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 7 q14 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
   have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 25 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 25 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 6 q2 25 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q3))) _ q19
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q3 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 q11 25 rfl rfl) (Tropic.Op.subRow q6 q11 q3)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 9 _ 25 rfl rfl) q15 _ (@Tropic.spot_intro q6 q16 12 q15 25 rfl rfl)
     (@Tropic.Op.subRow q6 q15 _))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 25 rfl rfl) q11 _ (@Tropic.spot_intro q6 q16 10 q11 25 rfl rfl) q2 _ (@Tropic.spot_intro q6 q16 6 q2 25 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q11)) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
   have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
   have q26 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 8 q9 25 rfl rfl) q25
   let q29 := Tropic.Step.two q6
   have q32 := @pole_prod _ _ _ _ _ _ _ X Z Y Z X' Z' Y' Z' a c b c qi1 qi2 f g k
   have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q13 q12) (@Iff.refl _) q32
   have q35 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q16 8 q9 25 rfl rfl) rfl
   have q39 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have q48 := @arrow_plus _ _ _ _ _ _ _ Z Z' c (@Graded.toSound _ _ _ _ _ _ _ qi2)
   have q49 := @pole_before_arrow _ _ _ _ _ _ _ (Obj.prod X Y) _ _ (fun p => Obj.prod (X' p) (Y' p)) _ _ (prod a b) qi1 qi2 _ _ _ _ q48 (Hom.prod f g) k
   have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q13 q15) (@Iff.refl _) q49
   have q59 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q16 11 _ 25 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
   have q71 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q73 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q3) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 (Scale.v t.h) q13 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
     (Tropic.Step.cmp_z _ _ _ _ q33) :); have q41 := (fun (q28 : ¬Tropic.Cmp q6 q29 q8 q10) => have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) q28 :); have q37 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 8)) q35 (Tropic.Pack.spot (Nat.pow 25 3)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q18)) _ q37 :); (Tropic.Lin.finish q6 q16 false q8 false
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q38 0 q39 q34 :) :); have q43 := (fun (q27 : ¬Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q34 (Tropic.Op.maxComp q6 q7 q9 q27) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (Tropic.spot_intro q6 q16 7 q14 25 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q45 :); have q51 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q34 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q13 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q33)
     (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q56 := (fun (q47 : Tropic.Promo q6 true q10 q15) => have q52 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q51 :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q29 q8 _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) (Classical.byContradiction q41) q34 (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q16 _ q29 q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) q15 _ (Tropic.spot_intro q6 q16 12 q15 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) q51 (@Tropic.Mag.twoMark q6 _))) :);
     have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 12 q15 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q13 25 rfl rfl) q50 q52 _ q54 (@Tropic.checked q6 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
     have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 12 q15 25 rfl rfl) q56 :); have q66 := (fun (q63 : Tropic.Good q6 true true q10) => have q64 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q63 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q34 q64 :) :); have q68 := (fun (q4 : ¬Tropic.Promo q6 true q10 q12) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) q4 :);
     have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q58 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12))) q57 _ q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q46) _ q61 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q6 _ 3 q10 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
     (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) q62 0 (@Tropic.checked q6 q16 _ 25 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q29 q8 _ (Tropic.spot_intro q6 q16 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) (Classical.byContradiction q41) q34 (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q16 _ q29 q10 _ (Tropic.spot_intro q6 q16 3 q10 25 rfl rfl) q12 _ (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) q69 q51 (@Tropic.Mag.twoMark q6 _))) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q16 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q13 25 rfl rfl) q33 (Tropic.Step.cmp_link _ q29 _ _ q69 q51) _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

theorem pole_add (f g : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole b (f+g) k ≤ₐ[t.h.v] a.pole b f k + a.pole b g k := by
  change a.pole b ((Hom.plus Y).comp (f.pair g)) k ≤ₐ[t.h.v] _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole a b (Hom.comp (Hom.plus Y) (Hom.pair f g)) k)
   let q3 := Scale.R.val (pole a b f k) + Scale.R.val (pole a b g k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   let q8 := max q7 0
   let q9 := Tropic.Step.zero q6
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := max (Scale.R.val (pole a (prod b b) (Hom.pair f g) k) - q3) 0
   let q12 := Tropic.Step.one q6
   let q13 := Tropic.Op.sub q6 q8 q7
   let q14 := max (q2 - Scale.R.val (pole a (prod b b) (Hom.pair f g) k)) 0
   let q15 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q12) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q7)
                                      (Tropic.fork q6 5 (fun h => q3) fun h => q2))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => q13) fun h => q9) (Tropic.fork q6 9 (fun h => q2 - Scale.R.val (pole a (prod b b)
     (Hom.pair f g) k)) fun h => Scale.R.val (pole a (prod b b) (Hom.pair f g) k))) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 q14 (q2 - Scale.R.val (pole a (prod b b) (Hom.pair f g) k))) fun h => q14)
     (Tropic.fork q6 13 (fun h => Scale.R.val (pole a (prod b b) (Hom.pair f g) k) - q3) fun h => Tropic.Op.sub q6 q11 (Scale.R.val (pole a (prod b b) (Hom.pair f g) k) - q3)))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 7 q13 29 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q8 29 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q15 8 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q8 29 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
   have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 29 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 29 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 6 q2 29 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q3))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 10 _ 29 rfl rfl) q2 _ (@Tropic.spot_intro q6 q15 6 q2 29 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _
     (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 9 _ 29 rfl rfl) q14 _ (@Tropic.spot_intro q6 q15 12 q14 29 rfl rfl) (@Tropic.Op.subRow q6 q14 _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 13 _ 29 rfl rfl) q3 _ (@Tropic.spot_intro q6 q15 5 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 10 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ q3)) _
     (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 13 _ 29 rfl rfl) q11 _ (@Tropic.spot_intro q6 q15 0 q11 29 rfl rfl) (@Tropic.Op.subRow q6 q11 _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
   have q24 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q15 8 q9 29 rfl rfl) q23
   let q27 := Tropic.Step.two q6
   have q30 := @pole_pair _ _ _ _ _ _ _ X Y Y X' Y' Y' a b b qi1 qi2 f g k
   have q31 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q12 q11) (@Iff.refl _) q30
   have q33 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q15 8 q9 29 rfl rfl) rfl
   have q37 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q47 := @arrow_plus _ _ _ _ _ _ _ Y Y' b (@Graded.toSound _ _ _ _ _ _ _ qi2)
   have q48 := @pole_before_arrow _ _ _ _ _ _ _ X _ _ X' _ _ a qi1 qi2 _ _ _ _ q47 (Hom.pair f g) k
   have q49 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q12 q14) (@Iff.refl _) q48
   have q57 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q15 11 _ 29 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
   have q60 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q15 14 _ 29 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
   have q71 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q73 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q3) => have q29 := (fun (q28 : ¬Tropic.Cmp q6 (Scale.v t.h) q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
     (Tropic.Step.cmp_z _ _ _ _ q31) :); have q39 := (fun (q26 : ¬Tropic.Cmp q6 q27 q8 q10) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 3 q10 29 rfl rfl) q26 :); have q35 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 29 8)) q33 (Tropic.Pack.spot (Nat.pow 29 3)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q35 :); (Tropic.Lin.finish q6 q15 false q8 false
     (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q6 q15 2 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q36 0 q37 q32 :) :); have q41 := (fun (q25 : ¬Tropic.Good q6 false false q13) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q39) q32 (Tropic.Op.maxComp q6 q7 q9 q25) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (Tropic.spot_intro q6 q15 7 q13 29 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q10 _ q22) _ q44 :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q12 29 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 2 q8 29 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q55 := (fun (q46 : Tropic.Promo q6 true q10 q14) =>
     have q51 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) q50 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q6 q15 _ _ (@Tropic.Mag.weak q6 q15 _ q27 q8 _
     (Tropic.spot_intro q6 q15 2 q8 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 3 q10 29 rfl rfl) (Classical.byContradiction q39) q32 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q15 _ q27 q10 _
     (Tropic.spot_intro q6 q15 3 q10 29 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 12 q14 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) q50 (@Tropic.Mag.twoMark q6 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 12 q14 29 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q12 29 rfl rfl) q49 q51 _ q53 (@Tropic.checked q6 q15 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 12 q14 29 rfl rfl) q55 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q56 (Tropic.Pack.spot (Nat.pow 29 11)) q57 :); have q66 := (fun
     (q63 : Tropic.Good q6 true true q10) => have q64 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q63 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 q64 :) :); have q68 := (fun
     (q4 : ¬Tropic.Promo q6 true q10 q11) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q11 29 rfl rfl) q4 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q59
     (Tropic.Pack.spot (Nat.pow 29 14)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q45 _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) :); (Tropic.Lin.finish q6 q15 true q10 true (Tropic.Pack.spot (Nat.pow 29 3))
     (@Tropic.spot_intro q6 _ 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
     (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))
     (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 14))))) q62 0 (@Tropic.checked q6 q15 _ 29 rfl rfl) q66 :) :);
     have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q6 q15 _ _ (@Tropic.Mag.weak q6 q15 _ q27 q8 _ (Tropic.spot_intro q6 q15 2 q8 29 rfl rfl) q10 _
     (Tropic.spot_intro q6 q15 3 q10 29 rfl rfl) (Classical.byContradiction q39) q32 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q15 _ q27 q10 _ (Tropic.spot_intro q6 q15 3 q10 29 rfl rfl) q11 _
     (Tropic.spot_intro q6 q15 0 q11 29 rfl rfl) q69 q50 (@Tropic.Mag.twoMark q6 _))) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q11 29 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q12 29 rfl rfl) q31
     (Tropic.Step.cmp_link _ q27 _ _ q69 q50) _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

theorem pole_neg (f : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole b (-f) k =ₐ[t.h.v] a.pole b f k := by
  have aux (f : X ⟶ₕ Y) : a.pole b (-f) k ≤ₐ[t.h.v] a.pole b f k := by
    rw [show -f = (-Hom.id Y).comp f by ext; simp]
    exact a.pole_before_arrow b.arrow_id.neg f k
  have h := aux (-f)
  rw [neg_neg] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (pole a b (-f) k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - Scale.R.val (pole a b f k)
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 q6
   let q9 := max (Scale.R.val (pole a b f k) - q2) 0
   let q10 := Tropic.Step.one q5
   let q11 := Tropic.Step.zero q5
   let q12 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q10) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => q8) fun h => Scale.R.val (pole a b f k))))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => Scale.R.val (pole a b f k) - q2) fun h => Tropic.Op.sub q5 q9 (Scale.R.val (pole a b f k) - q2))) (Tropic.fork q5 8
     (fun h => q7) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q7 q11) fun h => q11))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 8 q7 21 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q12 9 _ 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 8 q7 21 rfl rfl) (Tropic.Op.subRow q5 q7 q11)
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 21 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 0 q9 21 rfl rfl)
     (@Tropic.Op.subRow q5 q9 _))) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 2 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 21 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 21 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 21 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q16
   have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q11)
   have q19 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl) q18
   have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q19
   let q23 := Tropic.Step.two q5
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q10 q7) (@Iff.refl _) (aux f)
   have q40 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q12 7 _ 21 rfl rfl) (@Tropic.Op.maxX q5 _ q11)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q10 q9) (@Iff.refl _) h
   have q53 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q55 := fun (q1 : ¬AlmostEq (Scale.v t.h) q2 (Scale.R.val (pole a b f k))) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v t.h) q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q30 := (fun (q24 : Tropic.Cmp q5 q23 q6 q7) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 8 q7 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 1 q10 21 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q24 q28) _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ _ q10 _ (Tropic.spot_intro q5 q12 1 q10 21 rfl rfl) q6 _
     (Tropic.spot_intro q5 q12 2 q6 21 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q23 q6 _ (Tropic.spot_intro q5 q12 2 q6 21 rfl rfl) q7 _
     (Tropic.spot_intro q5 q12 8 q7 21 rfl rfl) q24 q28 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q12 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q12 8 q7 21 rfl rfl) q30 :); have q36 := (fun (q22 : ¬Tropic.Cmp q5 q23 q6 q8) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) q22 :);
     have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q31 (Tropic.Pack.spot (Nat.pow 21 3)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q6 _
     (Tropic.Lin.rzNeg _ _ _ q13)) _ q33 :); (Tropic.Lin.finish q5 q12 false q6 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q12 2 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.spot
     (Nat.pow 21 3)))) q34 0 (@Tropic.checked q5 q12 _ 21 rfl rfl) q28 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q28 :); have q38 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q7 q11) true
     (Tropic.Op.maxComp q5 q6 q11 q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q12 9 _ 21 rfl rfl) q38 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q40 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 9))) q39 :); have q46 := (fun (q43 : Tropic.Good q5 true true q8) => have q44 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q5 q6 q11) q43 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q28 q44 :) :); have q48 := (fun (q3 : ¬Tropic.Promo q5 true q8 q9) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 21 rfl rfl) q3 :); have q42 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q21 _ q41 :); (Tropic.Lin.finish q5 q12 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q5 _ 3 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot
     (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))
     (Tropic.Lin.plus _ _ _ _ _ q20 _ q42) 0 (@Tropic.checked q5 q12 _ 21 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 1 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 21 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q5 (Scale.v t.h)) :);
     have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q23 q6 _ (Tropic.spot_intro q5 q12 2 q6 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) (Classical.byContradiction q36) q28
     (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q23 q8 _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 0 q9 21 rfl rfl) q49 q37 (@Tropic.Mag.twoMark q5 _))) :);
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q10 21 rfl rfl) q52 (Tropic.Step.cmp_link _ q23 _ _ q49 q37) _ q51 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

theorem pole_sub (f g : X ⟶ₕ Y) (k : t.Speed := t.fast) :
    a.pole b (f-g) k ≤ₐ[t.h.v] a.pole b f k + a.pole b g k := by
  rw [sub_eq_add_neg]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (pole a b (f + -g) k)
   let q3 := Scale.R.val (pole a b g k)
   let q4 := Scale.R.val (pole a b f k) + q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := q2 - q4
   let q9 := max q8 0
   let q10 := Tropic.Step.zero q7
   let q11 := Tropic.Op.sub q7 q9 q10
   let q12 := Scale.R.val (pole a b (-g) k)
   let q13 := q12 - q3
   let q14 := Tropic.Step.one q7
   let q15 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q14) (Tropic.fork q7 2 (fun h => q9) fun h => q11)) (Tropic.fork q7 5 (Tropic.fork q7 4
                                      (fun h => Scale.R.val (pole a b f k)) fun h => q3) (Tropic.fork q7 6 (fun h => q4) fun h => q8))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q2) fun h => Tropic.Op.sub q7 q9 q8)
     (Tropic.fork q7 10 (fun h => q10) fun h => q12)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Scale.R.val (pole a b f k) + q12) fun h => Scale.R.val (pole a b (f + -g) k) - (Scale.R.val (pole a b f k) + q12)) (Tropic.fork q7 14
     (fun h => Tropic.Op.sub q7 (max (Scale.R.val (pole a b (f + -g) k) - (Scale.R.val (pole a b f k) + q12)) 0) (Scale.R.val (pole a b (f + -g) k) - (Scale.R.val (pole a b f k) + q12))) fun h => max (Scale.R.val (pole a b
     (f + -g) k) - (Scale.R.val (pole a b f k) + q12)) 0))) }
   have q16 := Tropic.spot_intro q7 q15 4 (Scale.R.val (pole a b f k)) 31 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 5 q3 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 q4 31 rfl rfl) (@Eq.refl (Hy ℝ) q4)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 7 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 q4 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q2 31 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 9 _ 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q15 7 q8 31 rfl rfl) q9 _ (@Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) _
     (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q11 _ (@Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q10 _ (@Tropic.spot_intro q7 q15 10 q10 31 rfl rfl) q9 _ (@Tropic.spot_intro q7 q15 2 q9 31 rfl rfl)
     (@Tropic.Op.subRow q7 q9 q10)))
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q3 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 11 q12 31 rfl rfl) (Tropic.Op.subRow q7 q12 q3)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 15 _ 31 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ q16 q12 _ (@Tropic.spot_intro q7 q15 11 q12 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 12 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q15 _ _
     (@Tropic.spot_intro q7 q15 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 12 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q7 q15 8 q2 31 rfl rfl) (@Tropic.Op.subRow q7 q2 _))) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q23
   have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
   have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q15 10 q10 31 rfl rfl) q25
   let q29 := Tropic.Step.two q7
   have q30 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q11 _ (@Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 10 q10 31 rfl rfl) q9 _
     (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
   have q31 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q15 10 q10 31 rfl rfl) rfl
   have q36 := @pole_neg _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 g k
   have q37 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v t.h) q14 q13) (@Iff.refl _) q36
   have q54 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q15 14 _ 31 rfl rfl) (@Tropic.Op.maxX q7 _ q10)
   have q66 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have q68 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q4) => have q35 := (fun (q34 : ¬Tropic.Cmp q7 (Scale.v t.h) q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35)
     (Tropic.Step.cmp_z _ _ _ _ q37) :); have q40 := (fun (q28 : ¬Tropic.Cmp q7 q29 q9 q11) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q28 :); have q33 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 31 10)) q31 (Tropic.Pack.spot (Nat.pow 31 3)) q32 :); (Tropic.Lin.finish q7 q15 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
     (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q7 q15 _ 31 rfl rfl) q38 :) :); have q42 := (fun (q27 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 (Tropic.Op.maxComp q7 q8 q10 q27) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (@Tropic.spot_intro q7 q15 9 _ 31 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q11 _ q24) _ q45 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (Classical.byContradiction q35)
     (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q7 (Scale.v t.h)) :); have q51 := (fun (q47 : Tropic.Promo q7 true q11 (max (Scale.R.val (pole a b (f + -g) k) - (Scale.R.val (pole a b f k) + q12)) 0)) =>
     have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q7 q15 _ _ (@Tropic.Mag.weak q7 q15 _ q29 q9 _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl)
     (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q15 _ q29 q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 15 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q11 _ _ q47)
     (@Tropic.Step.cmp_link q7 q29 q9 q11 (Classical.byContradiction q40) q38) (@Tropic.Mag.twoMark q7 _))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 15 _ 31 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_add G κC C κH H t W X Y X' Y' a b qi1 qi2 f _ k)) (@Tropic.Step.cmp_link q7 q29 q11 _ (@Tropic.Step.promo_cmp q7 q11 _ _ q47)
     (@Tropic.Step.cmp_link q7 q29 q9 q11 (Classical.byContradiction q40) q38)) _ q49 (@Tropic.checked q7 q15 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q15 15 _ 31 rfl rfl) q51 :); have q60 := (fun (q57 : Tropic.Good q7 true true q11) => have q58 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 q8 q10) q57 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 q58 :) :); have q62 := (fun (q5 : ¬Tropic.Promo q7 true q11 q13) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) q5 :);
     have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q53 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15))) q52 _ q55 :); (Tropic.Lin.finish q7 q15 true q11 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q7 _ 3 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
     (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q56) 0 (@Tropic.checked q7 q15 _ 31 rfl rfl) q60 :) :);
     have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 :); have q65 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q7 q15 _ _
     (@Tropic.Mag.weak q7 q15 _ q29 q9 _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q15 _ q29 q11 _
     (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q13 _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) q63 q64 (@Tropic.Mag.twoMark q7 _))) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) q37 (Tropic.Step.cmp_link _ q29 _ _ q63 q64) _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
   exact Classical.byContradiction q68)
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square

namespace OAI.NumberTheory.RankCircuits.HX.Sizes
open Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits.HX.Sizes
