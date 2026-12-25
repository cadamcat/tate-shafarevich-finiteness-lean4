-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

open scoped HX.Sizes
set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  [C.Compact] [W.Graded]
  {X Y : C.Obj} {X' Y' X₀ Y₀ : HPrime → H.Obj}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

theorem Shrink.fee_mod (h : a.Shrink a₀ i s) (U : X.Sub) :
    t.r.Mod (a.fee i U) := by
  have n := a.fee_nonneg a₀.legal_hot h.legal_i U
  have e := h.fee_top_sub U
  have l : 0 ≤ a.fee i ⊤ - a.fee i U := by rw [e]; exact rebate_nonneg ..
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (fee a i U)
   let q3 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (fee a i ⊤ - fee a i U))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (fee a i ⊤) - q2) (Tropic.fork q5 2 (fun h => Tropic.Step.zero q5) (Tropic.fork q5 3 (fun h =>
                                     Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)) fun h => Scale.R.val (fee a i ⊤)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val (vol a₀) - (Scale.R.val
     (vol a) - Scale.R.val (fee a i ⊤))) (Tropic.fork q5 7 (fun h => Scale.R.val (vol a₀)) (Tropic.fork q5 8 (fun h => q2) fun h => Tropic.Step.one q5))) }
   have q7 := Tropic.spot_intro q5 q6 1 (Scale.R.val (fee a i ⊤) - q2) 19 rfl rfl
   have q8 := Tropic.spot_intro q5 q6 2 (Tropic.Step.zero q5) 19 rfl rfl
   have q9 := Tropic.Op.subRow q5 (Tropic.Step.zero q5) (Scale.R.val (fee a i ⊤) - q2)
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q6 0 q3 19 rfl rfl) _ _ q7 _ _ q8 q9
   have q11 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q12 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q13 := @Iff.mp _ (Tropic.Good q5 true false (Scale.R.val (fee a i ⊤) - q2)) (@RTrop.le G 0 (fee a i ⊤ - fee a i U)) l
   have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8 q12) (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q7 q13)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q6 _ (@Tropic.Lin.radd q5 q6 _ _ (@Tropic.spot_intro q5 q6 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q6 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q6 5 _ 19 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q6 _ _ (@Tropic.spot_intro q5 q6 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q6 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q6 7 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q6 _ (@Tropic.Lin.radd q5 q6 _ _ q7 q2 _ (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q6 4 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q10
   have q18 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q20 := Tropic.spot_intro q5 q6 7 (Scale.R.val (vol a₀)) 19 rfl rfl
   have q22 := Tropic.spot_intro q5 q6 9 (Tropic.Step.one q5) 19 rfl rfl
   have q23 := @mod_vol _ _ _ _ _ _ _ X X₀ a₀ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) (Roof.fast t)
   have q31 := Tropic.spot_intro q5 q6 5 (Scale.R.val (vol a)) 19 rfl rfl
   have q33 := @mod_vol _ _ _ _ _ _ _ X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) (Roof.fast t)
   have q50 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (fee a i U)) n
   have q57 := fun (q1 : ¬Scale.Mod t.r q2) => have q24 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q29 := (fun (q21 : Tropic.Promo q5 false q2 (Scale.R.val (vol a₀))) => have q25 := (Tropic.Step.cmp_link _
     (Tropic.Step.two q5) _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q24 :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q22 q23 q25 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q27 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _
     (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) _ _ q20 (Tropic.Step.promo_cmp _ _ _ _ q21) q24 (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) q1
     (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@volume G κC C κH H t W X X' X₀ a a₀ i s h))) _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) (@Tropic.checked q5 q6 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
     have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q8 q19) (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q29) :); have q38 := (fun
     (q32 : Tropic.Promo q5 true q2 (Scale.R.val (vol a))) => have q34 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q24 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q22 q33 q34
     (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q36 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) _ _ q31 (Tropic.Step.promo_cmp _ _ _ _ q32) q24 (Tropic.Mag.twoMark q5 (Scale.v t.r)) :);
     have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) q1 (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@volume G κC C κH H t W X X' X₀ a a₀ i s h))) _
     (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q5 q6 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q40 := (Tropic.Mag.strong _ _ (Scale.v s) _ _ _ q22 _ _ (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) q1
     (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@volume G κC C κH H t W X X' X₀ a a₀ i s h))) :); have q43 := (fun (q39 : Tropic.Promo q5 true q2 (Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) =>
     have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q5 q6 _ _ q2 _ (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q6 6 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q5 q2 _ _ q39) q24
     (@Tropic.Mag.twoMark q5 _)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q6 6 _ 19 rfl rfl) _ _ q22 (@Iff.mp _ _ (@Iff.refl _) (@volume G κC C κH H t W X X' X₀ a a₀ i s h)) (@Tropic.Step.cmp_link q5 _ q2 _
     (@Tropic.Step.promo_cmp q5 q2 _ _ q39) q24) _ q41 (@Tropic.checked q5 q6 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q6 6 _ 19 rfl rfl) q43 :);
     have q52 := (fun (q49 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 (Tropic.Step.sign_zero _ _ q50 q49) :); have q54 := (fun (q15 : ¬Tropic.Promo q5 true q2 q3) =>
     have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q6 0 q3 19 rfl rfl) q15 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q44 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 0))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q38) _ q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q18 _ q30) _ q47 :); (Tropic.Lin.finish q5 q6 true q2 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q5 q6 8 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))) q48 0 (@Tropic.checked q5 q6 _ 19 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q54) :);
     (Tropic.Lin.finish q5 q6 true q3 true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
        (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0
        (@Tropic.checked q5 q6 _ 19 rfl rfl) q55 :)
   exact Classical.byContradiction q57)

theorem Shrink.damage_mod (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s) (f : X ⟶ₕ Y) :
    t.r.Mod (Scale.sumOn t.pays (a.damage b i j f)) := by
  have e : Scale.sumOn t.pays (a.damage b i j f) =
      (a ×ᵥ b).fee (fun p => (i p).prod (j p)) f.graph - a.fee i ⊤ :=
    Scale.sumOn_sub t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _)
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := fee (Bundle.prod a b) (fun p => Hom.prod (i p) (j p)) f.graph
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q9 := Tropic.Step.two q5
   let q10 := Scale.R.val q2
   let q11 := q10 - Scale.R.val (fee a i ⊤)
   have q12 := Tropic.Op.subRow q5 q10 (Scale.R.val (fee a i ⊤))
   have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q11) (Tropic.fork q5 2 (fun h => Scale.R.val (fee a i ⊤)) fun h => q10) }) 1 q11 7 rfl rfl
   have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q11) (Tropic.fork q5 2 (fun h => Scale.R.val (fee a i ⊤)) fun h => q10) }) 2 (Scale.R.val
     (fee a i ⊤)) 7 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q11) (Tropic.fork q5 2 (fun h => Scale.R.val (fee a i ⊤)) fun h => q10) }) 3 q10 7 rfl rfl
   have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
   have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q11) (Tropic.fork q5 2 (fun h => Scale.R.val (fee a i ⊤)) fun h => q10) }) 0 (Tropic.Step.one q5) 7 rfl rfl
   have q30 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q11) (Tropic.fork q5 2 (fun h => Scale.R.val (fee a i ⊤)) fun h => q10) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q32 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (q2 - fee a i ⊤))) => have q20 := (fun (q17 : Tropic.Cmp q5 q9 q11 q10) => have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q10 _ q15 _ _
     (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) (@fee_mod G κC C κH H t W qi1 qi2 _ _ _ _ _ _ s (@prod G κC C κH H t W X Y X' Y' a b X₀ Y₀ a₀ b₀ i j s qi1 qi2 h k) _) (@Tropic.Step.cmp_link q5 q9 q11 q10 q17 (@Tropic.Step.cmp_z q5 _ q11 _ q1))
     (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q9 q11 _ q13 q10 _ q15 q17 (@Tropic.Step.cmp_z q5 _ q11 _ q1) (@Tropic.Mag.twoMark q5 _)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) _ _ q13 q1 q7 _ q18 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q11 (Tropic.Step.one q5) q1 :); have q25 := (fun
     (q8 : ¬Tropic.Cmp q5 q9 q11 (Scale.R.val (fee a i ⊤))) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q20) (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q8) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q16) _ q21 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q11 7 rfl rfl) _ q22 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q23 :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q27 (@fee_mod _ _ _ _ _ _ _ qi1 qi2 _ _ _ _ _ _ _ h ⊤) q26
     (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q5 _ _ q9 q11 _ q13 _ _ q14 (Classical.byContradiction q25) q23 (@Tropic.Mag.twoMark q5 _)) :);
     have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q13 q1 q7 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
   exact Classical.byContradiction q32)

theorem Shrink.budget_iff (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s)
    (f : X ⟶ₕ Y) {c : ℝˢ} (hc : t.r.Mod c) (le : σ ≤ s) :
    a₀.Budget σ b₀ f (c + Scale.sumOn t.pays (a.damage b i j f)) ↔
      a.Budget σ b f c := by
  constructor
  · intro q
    have pf := (h.mod_pole k f).mp (q.afford (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qqi1 qqi2
                                                  have qq2 := @Roof.pays_light G t
                                                  let qq3 := c + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))
                                                  have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                  have qq8 := fun (qq4 : Tropic.Good qq6 false false (Tropic.Step.one qq6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq4)
                                                  have qq9 := @damage_mod _ _ _ _ _ _ _ qqi1 qqi2 _ _ _ _ _ _ _ _ _ _ _ _ _ h k f
                                                  let qq11 := Tropic.Step.two qq6
                                                  have qq12 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => Tropic.Step.one qq6) fun h => qq3) (Tropic.fork qq6 2 (fun h => Scale.R.val
                                                    (Scale.sumOn t.pays (damage a b i j f))) fun h => c) }) 3 c 7 rfl rfl
                                                  have qq13 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => Tropic.Step.one qq6) fun h => qq3) (Tropic.fork qq6 2 (fun h => Scale.R.val
                                                    (Scale.sumOn t.pays (damage a b i j f))) fun h => c) }) 2 (Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) 7 rfl rfl
                                                  have qq14 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => Tropic.Step.one qq6) fun h => qq3) (Tropic.fork qq6 2 (fun h => Scale.R.val
                                                    (Scale.sumOn t.pays (damage a b i j f))) fun h => c) }) 1 qq3 7 rfl rfl
                                                  have qq15 := Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ qq14 (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq3)
                                                  have qq16 := Tropic.Lin.ofZero _ _ false qq3 _ (Tropic.Lin.rzNeg _ _ _ qq15)
                                                  have qq28 := Tropic.spot_intro qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => Tropic.Step.one qq6) fun h => qq3) (Tropic.fork qq6 2 (fun h => Scale.R.val
                                                    (Scale.sumOn t.pays (damage a b i j f))) fun h => c) }) 0 (Tropic.Step.one qq6) 7 rfl rfl
                                                  have qq31 := Tropic.checked qq6 ({ base := 7, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => Tropic.Step.one qq6) fun h => qq3) (Tropic.fork qq6 2 (fun h => Scale.R.val
                                                    (Scale.sumOn t.pays (damage a b i j f))) fun h => c) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                  have qq33 := fun (qq1 : ¬Scale.Mod t.r qq3) => have qq20 := (fun (qq17 : Tropic.Cmp qq6 qq11 qq3 c) => have qq18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 _ _ _ c _ qq12 _ _
                                                    (@Tropic.spot_intro qq6 _ 0 _ 7 rfl rfl) hc (@Tropic.Step.cmp_link qq6 qq11 qq3 c qq17 (@Tropic.Step.cmp_z qq6 _ qq3 _ qq1)) (@Tropic.Mag.rootMark qq6 _)) _
                                                    (@Tropic.Mag.weak qq6 _ _ qq11 qq3 _ qq14 c _ qq12 qq17 (@Tropic.Step.cmp_z qq6 _ qq3 _ qq1) (@Tropic.Mag.twoMark qq6 _)) :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (@Tropic.spot_intro qq6 _ 0 _ 7 rfl rfl) _ _ qq14 qq1 qq8 _ qq18 (@Tropic.checked qq6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq19 :) :);
                                                    have qq21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq12 qq20 :); have qq24 := (Tropic.Step.cmp_z qq6 (Scale.v t.r) qq3 (Tropic.Step.one qq6) qq1 :); have qq26 := (fun
                                                    (qq10 : ¬Tropic.Cmp qq6 qq11 qq3 (Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) => have qq22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq13 qq10 :);
                                                    have qq23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) qq21 (Tropic.Pack.spot (Nat.pow 7 2)) qq22 :); (Tropic.Lin.finish _ _ _ _ false _
                                                    (@Tropic.spot_intro qq6 _ 1 qq3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq23) 0 (@Tropic.checked qq6 _ _ 7 rfl rfl) qq24 :) :); have qq27 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction qq26) qq24 :); have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq13 _ _ qq28 qq9 qq27 (Tropic.Mag.rootMark qq6 (Scale.v t.r)) :);
                                                    have qq30 := (Tropic.Mag.plus _ _ _ _ qq29 _ (@Tropic.Mag.weak qq6 _ _ qq11 qq3 _ qq14 _ _ qq13 (Classical.byContradiction qq26) qq24 (@Tropic.Mag.twoMark qq6 _)) :);
                                                    have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq14 qq1 qq8 _ qq30 qq31 :); (Tropic.Mag.finish _ _ qq32 :)
                                                  exact Classical.byContradiction qq33)))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2
     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
     let qq5 := Scale.R.val (pole a b f)
     let qq6 := max (qq5 - c) 0
     let qq7 := Tropic.Op.sub qq4 qq6 (Tropic.Step.zero qq4)
     have qq8 := @Roof.pays_light G t
     let qq9 := Tropic.Step.cost qq4 (Scale.v σ)
     let qq10 := Tropic.Step.one qq4
     let qq11 : (Tropic.Basis qq4) := { base := 31, env := Tropic.fork qq4 8 (Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq10) (Tropic.fork qq4 2 (fun h => Scale.v σ) fun h => Scale.R.val
                                          (pole a₀ b₀ f) - (qq5 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => qq6) fun h => qq7) (Tropic.fork qq4 6 (fun h => qq5 - c)
                                          (Tropic.fork qq4 7 (fun h => c) fun h => qq5)))) (Tropic.fork qq4 12 (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => Tropic.Op.sub qq4 qq6 (qq5 - c)) fun h => Tropic.Step.zero qq4)
       (Tropic.fork qq4 11 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => c + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork qq4 14 (Tropic.fork qq4 13 (fun h => Scale.R.val
       (pole a₀ b₀ f) - (c + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) fun h => Scale.R.val (pole a₀ b₀ f)) (Tropic.fork qq4 15 (fun h => Tropic.Op.sub qq4 (max (Scale.R.val (pole a₀ b₀ f) - (c + Scale.R.val (Scale.sumOn t.pays
       (damage a b i j f)))) 0) (Scale.R.val (pole a₀ b₀ f) - (c + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) (Tropic.fork qq4 16 (fun h => max (Scale.R.val (pole a₀ b₀ f) - (c + Scale.R.val (Scale.sumOn t.pays
       (damage a b i j f)))) 0) fun h => qq5 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))))) }
     have qq12 := Tropic.spot_intro qq4 qq11 6 (qq5 - c) 31 rfl rfl
     have qq13 := Tropic.Lin.radd _ _ _ _ qq12 _ _ (Tropic.spot_intro qq4 qq11 7 c 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 8 qq5 31 rfl rfl) (Tropic.Op.subRow qq4 qq5 c)
     have qq14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq4 qq11 9 _ 31 rfl rfl) _ _ qq12 _ _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Tropic.Op.subRow qq4 qq6 (qq5 - c))
     have qq15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq13) _ qq14
     have qq16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq11 _ (@Tropic.Lin.radd qq4 qq11 qq7 _ (@Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 10 _ 31 rfl rfl) qq6 _
       (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (@Tropic.Op.subRow qq4 qq6 _))) _ (@Tropic.Lin.radd qq4 qq11 c _ (Tropic.spot_intro qq4 qq11 7 c 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 11 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro qq4 qq11 12 _ 31 rfl rfl) rfl)
     have qq17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq11 _ _ (@Tropic.spot_intro qq4 qq11 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 14 _ 31 rfl rfl)
       (@Tropic.Op.subRow qq4 _ _)) _ (@Tropic.Lin.rzNeg qq4 qq11 _ (@Tropic.Lin.radd qq4 qq11 _ _ (@Tropic.spot_intro qq4 qq11 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 13 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro qq4 qq11 16 _ 31 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
     have qq18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq11 _ (@Tropic.Lin.radd qq4 qq11 qq5 _ (Tropic.spot_intro qq4 qq11 8 qq5 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 11 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro qq4 qq11 17 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq4 qq11 _ (@Tropic.Lin.radd qq4 qq11 _ _ (@Tropic.spot_intro qq4 qq11 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 17 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro qq4 qq11 14 _ 31 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
     have qq19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq15 _ qq16) _ (Tropic.Lin.rzPlus _ _ _ qq17 _ qq18)
     have qq20 := Tropic.spot_intro qq4 qq11 10 (Tropic.Step.zero qq4) 31 rfl rfl
     have qq21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq4))
     have qq23 := Tropic.Lin.ofGood _ _ false qq6 true _ _ qq20 rfl
     let qq45 := Tropic.Step.two qq4
     have qq59 := Tropic.Lin.ofGood _ _ true qq7 false _ _ (@Tropic.spot_intro qq4 qq11 15 _ 31 rfl rfl) (@Tropic.Op.maxX qq4 _ _)
     have qq64 := Tropic.Op.maxY qq4 (qq5 - c) (Tropic.Step.zero qq4)
     have qq73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl)
     have qq74 := Tropic.Mag.ofUnit _ _ (Scale.v s) _ (Tropic.Mag.negUnit _ _ _ qq73)
     have qq75 := Tropic.spot_intro qq4 qq11 2 (Scale.v σ) 31 rfl rfl
     have qq79 := fun (qq77 : Tropic.Good qq4 false false qq9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq77)
     have qq93 := Tropic.spot_intro qq4 qq11 3 (Scale.R.val (pole a₀ b₀ f) - (qq5 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) 31 rfl rfl
     have qq94 := @pole_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h k qqi1 qqi2 _ pf
     have qq95 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v s) qq10 (Scale.R.val (pole a₀ b₀ f) - (qq5 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) (@Iff.refl _) qq94
     have qq96 := Tropic.checked qq4 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) 31 rfl rfl
     have qq98 := fun (qq1 : ¬Budget a σ b f c) => have qq30 := (fun (qq28 : ¬Tropic.Cmp qq4 (Scale.v σ) qq10 qq6) => qq1 (@And.intro _ _ (@And.left _ _ q) (@Iff.mpr _ _ (@Iff.refl _) qq28)) :); have qq31 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq30) (@Tropic.Step.cmp_z qq4 _ qq10 _ (@Iff.mp _ _ (@Iff.refl _) (@pole_change G κC C κH H t W X Y X' Y' a b X₀ Y₀ a₀ b₀ i j s h k qqi1 qqi2 f pf))) :); have qq33 := (fun
       (qq22 : ¬Tropic.Good qq4 false false (Tropic.Op.sub qq4 qq6 (qq5 - c))) => have qq24 := (Tropic.Op.maxComp qq4 (qq5 - c) (Tropic.Step.zero qq4) qq22 :); have qq25 := (Tropic.Lin.ofGood _ _ false qq6 true _ _
       (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) qq24 :); have qq26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) qq25 :);
       have qq27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq11 _ qq6 _ (@Tropic.Lin.radd qq4 qq11 qq7 _ (@Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ qq20 qq6 _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl)
       (@Tropic.Op.subRow qq4 qq6 _))) _ qq26 :); (Tropic.Lin.finish qq4 qq11 false qq6 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 5))))) qq27 0 (@Tropic.checked qq4 qq11 _ 31 rfl rfl) qq31 :) :); have qq34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq33) :); have qq35 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _
       (@Tropic.spot_intro qq4 qq11 9 _ 31 rfl rfl) qq34 :); have qq36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq20 qq21) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 9))) qq35 :); have qq37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq19) _ qq36 :); have qq44 := (fun (qq39 : Tropic.Good qq4 false false qq7) => have qq40 := (Tropic.Lin.ofGood _ _ false qq6 true _ _
       (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) qq39 :); have qq41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) qq40 :);
       have qq42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq11 _ qq6 _ (@Tropic.Lin.radd qq4 qq11 qq7 _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ qq20 qq6 _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl)
       (@Tropic.Op.subRow qq4 qq6 _))) _ qq41 :); (Tropic.Lin.finish qq4 qq11 false qq6 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 5))))) qq42 0 (@Tropic.checked qq4 qq11 _ 31 rfl rfl) qq31 :) :); have qq47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl)
       (Classical.byContradiction qq30) (@Tropic.Step.cmp_z qq4 _ qq10 _ (@Iff.mp _ _ (@Iff.refl _) (@pole_change G κC C κH H t W X Y X' Y' a b X₀ Y₀ a₀ b₀ i j s h k qqi1 qqi2 f pf))) (Tropic.Mag.rootMark qq4 (Scale.v σ)) :);
       have qq53 := (fun (qq48 : ¬Tropic.Cmp qq4 qq45 qq6 qq7) => have qq49 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) qq48 :); have qq50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 10))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) qq49 :); have qq51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq11 _ qq6 _ (@Tropic.Lin.radd qq4 qq11 qq7 _
       (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ qq20 qq6 _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (@Tropic.Op.subRow qq4 qq6 _))) _ qq50 :); (Tropic.Lin.finish qq4 qq11 false qq6 true (Tropic.Pack.spot (Nat.pow 31 4))
       (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) qq51 0 (@Tropic.checked qq4 qq11 _ 31 rfl rfl) qq31 :) :); have qq54 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) (Classical.byContradiction qq53) qq31 (Tropic.Mag.twoMark qq4 (Scale.v σ)) :); have qq57 := (fun (qq38 : Tropic.Promo qq4 true qq7 (max
       (Scale.R.val (pole a₀ b₀ f) - (c + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) 0)) => have qq46 := (Tropic.Step.cmp_link _ qq45 _ _ (@Tropic.Step.promo_cmp qq4 qq7 _ _ qq38) qq44 :); have qq55 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak qq4 qq11 _ qq45 qq7 _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 16 _ 31 rfl rfl) (@Tropic.Step.promo_cmp qq4 qq7 _ _ qq38) qq44 (@Tropic.Mag.twoMark qq4 _)) _ qq54 :);
       have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 qq11 16 _ 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ q)) qq46 _
       (Tropic.Mag.plus _ _ _ _ qq47 _ qq55) (@Tropic.checked qq4 qq11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq56 :) :); have qq58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq4 qq11 16 _ 31 rfl rfl) qq57 :);
       have qq69 := (fun (qq63 : Tropic.Good qq4 true true qq7) => have qq65 := (Tropic.Lin.ofGood _ _ false qq6 true _ _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) (Tropic.Step.sign_zero _ qq7 qq64 qq63) :);
       have qq66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) qq65 :); have qq67 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero qq4 qq11 _ qq6 _ (@Tropic.Lin.radd qq4 qq11 qq7 _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ qq20 qq6 _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (@Tropic.Op.subRow qq4 qq6 _))) _ qq66 :);
       (Tropic.Lin.finish qq4 qq11 false qq6 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
       (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) qq67 0
       (@Tropic.checked qq4 qq11 _ 31 rfl rfl) qq31 :) :); have qq71 := (fun (qq2 : ¬Tropic.Promo qq4 false qq7 (Scale.R.val (pole a₀ b₀ f) - (qq5 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) =>
       have qq60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq4 qq11 3 _ 31 rfl rfl) qq2 :); have qq61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 15)) qq59 (Tropic.Pack.spot (Nat.pow 31 3)) qq60 :);
       have qq62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) qq58 _ qq61 :); (Tropic.Lin.finish qq4 qq11 true qq7 true (Tropic.Pack.spot (Nat.pow 31 5)) (@Tropic.spot_intro qq4 _ 5 qq7 31 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7))
       (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
       (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 3)))))
       (Tropic.Lin.plus _ _ _ _ _ qq37 _ qq62) 0 (@Tropic.checked qq4 qq11 _ 31 rfl rfl) qq69 :) :); have qq72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq71) :); have qq85 := (fun (qq76 : Tropic.Cmp qq4 qq45 qq9 qq10) =>
       have qq80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 0 qq9 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) qq76 qq79 (Tropic.Mag.twoMark qq4 (Scale.v s)) :);
       have qq81 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq11 0 qq9 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq74 _ qq80) (@Tropic.checked qq4 qq11 _ 31 rfl rfl) :); have qq82 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Classical.byContradiction qq30) (@Tropic.Step.cmp_z qq4 _ qq10 _ (@Iff.mp _ _ (@Iff.refl _)
       (@pole_change G κC C κH H t W X Y X' Y' a b X₀ Y₀ a₀ b₀ i j s h k qqi1 qqi2 f pf))) qq81 :); have qq83 := (Tropic.Mag.plus _ _ _ _ qq82 _ (@Tropic.Mag.plus qq4 qq11 _ _ (@Tropic.Mag.weak qq4 qq11 _ qq45 qq7 _
       (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 3 _ 31 rfl rfl) qq72 qq44 (Tropic.Mag.twoMark qq4 (Scale.v s))) _ (@Tropic.Mag.weak qq4 qq11 _ qq45 qq6 _
       (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) qq7 _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) (Classical.byContradiction qq53) qq31 (Tropic.Mag.twoMark qq4 (Scale.v s)))) :); have qq84 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro qq4 qq11 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_change G κC C κH H t W X Y X' Y' a b X₀ Y₀ a₀ b₀ i j s h k qqi1 qqi2 f pf))
       (Tropic.Step.cmp_link _ qq45 _ _ qq72 qq44) _ qq83 (@Tropic.checked qq4 qq11 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq84 :) :); have qq86 := (Tropic.Mag.weak _ _ _ qq45 _ _ (Tropic.spot_intro qq4 qq11 0 qq9 31 rfl rfl) _ _ qq75
       (Tropic.Step.cost_ub _ _ qq85) qq79 (Tropic.Mag.twoMark qq4 (Scale.v s)) :); have qq87 := (Tropic.Step.cmp_link _ qq45 _ _ (Tropic.Step.cost_ub _ _ qq85) qq79 :); have qq88 := (Tropic.Mag.weak _ _ _ _ _ _ qq75 _ _
       (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) le qq87 (Tropic.Mag.rootMark qq4 (Scale.v s)) :); have qq89 := (Tropic.Mag.plus _ _ _ _ qq74 _ (Tropic.Mag.plus _ _ _ _ qq86 _ qq88) :); have qq90 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro qq4 qq11 0 qq9 31 rfl rfl) _ qq89 (@Tropic.checked qq4 qq11 _ 31 rfl rfl) :); have qq91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) _ _
       (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) (Classical.byContradiction qq30) (@Tropic.Step.cmp_z qq4 _ qq10 _ (@Iff.mp _ _ (@Iff.refl _) (@pole_change G κC C κH H t W X Y X' Y' a b X₀ Y₀ a₀ b₀ i j s h k qqi1 qqi2 f pf))) qq90 :);
       have qq92 := (Tropic.Mag.plus _ _ _ _ qq91 _ (@Tropic.Mag.plus qq4 qq11 _ _ (@Tropic.Mag.weak qq4 qq11 _ qq45 qq7 _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 3 _ 31 rfl rfl) qq72 qq44
       (Tropic.Mag.twoMark qq4 (Scale.v s))) _ (@Tropic.Mag.weak qq4 qq11 _ qq45 qq6 _ (Tropic.spot_intro qq4 qq11 4 qq6 31 rfl rfl) qq7 _ (Tropic.spot_intro qq4 qq11 5 qq7 31 rfl rfl) (Classical.byContradiction qq53) qq31
       (Tropic.Mag.twoMark qq4 (Scale.v s)))) :); have qq97 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq93 _ _ (Tropic.spot_intro qq4 qq11 1 qq10 31 rfl rfl) qq95 (Tropic.Step.cmp_link _ qq45 _ _ qq72 qq44) _ qq92 qq96 :);
       (Tropic.Mag.finish _ _ qq97 :)
     exact Classical.byContradiction qq98)
  · intro q
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2
     have qq2 := @Roof.pays_light G t
     let qq3 := c + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := Scale.R.val (pole a₀ b₀ f) - qq3
     let qq8 := max qq7 0
     let qq9 := Tropic.Op.sub qq6 qq8 (Tropic.Step.zero qq6)
     let qq10 := Tropic.Step.cost qq6 (Scale.v σ)
     let qq11 := Tropic.Step.one qq6
     let qq12 : (Tropic.Basis qq6) := { base := 31, env := Tropic.fork qq6 8 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq10) fun h => qq11) (Tropic.fork qq6 2 (fun h => Scale.v σ) fun h => Scale.R.val
                                          (pole a₀ b₀ f) - (Scale.R.val (pole a b f) + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => qq8) fun h => qq9) (Tropic.fork qq6 6 (fun h => c)
                                          (Tropic.fork qq6 7 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => qq3)))) (Tropic.fork qq6 12 (Tropic.fork qq6 10 (Tropic.fork qq6 9 (fun h => qq7) fun h => Scale.R.val
       (pole a₀ b₀ f)) (Tropic.fork qq6 11 (fun h => Tropic.Op.sub qq6 qq8 qq7) fun h => Tropic.Step.zero qq6)) (Tropic.fork qq6 14 (Tropic.fork qq6 13 (fun h => Scale.R.val (pole a b f) - c) fun h => Scale.R.val (pole a b f))
       (Tropic.fork qq6 15 (fun h => Tropic.Op.sub qq6 (max (Scale.R.val (pole a b f) - c) 0) (Scale.R.val (pole a b f) - c)) (Tropic.fork qq6 16 (fun h => max (Scale.R.val (pole a b f) - c) 0) fun h => Scale.R.val
       (pole a b f) + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))))) }
     have qq13 := Tropic.spot_intro qq6 qq12 7 (Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) 31 rfl rfl
     have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 6 c 31 rfl rfl) _ _ qq13 _ _ (Tropic.spot_intro qq6 qq12 8 qq3 31 rfl rfl) (@Eq.refl (Hy ℝ) qq3)
     have qq15 := Tropic.spot_intro qq6 qq12 10 (Scale.R.val (pole a₀ b₀ f)) 31 rfl rfl
     have qq16 := Tropic.Op.subRow qq6 (Scale.R.val (pole a₀ b₀ f)) qq3
     have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 9 qq7 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 8 qq3 31 rfl rfl) _ _ qq15 qq16
     have qq18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq14) _ (Tropic.Lin.rzNeg _ _ _ qq17)
     have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq12 _ _ (@Tropic.spot_intro qq6 qq12 11 _ 31 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq12 9 qq7 31 rfl rfl) qq8 _ (@Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl)
       (@Tropic.Op.subRow qq6 qq8 qq7)) _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 qq9 _ (@Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 12 _ 31 rfl rfl) qq8 _
       (@Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (@Tropic.Op.subRow qq6 qq8 _)))
     have qq20 := Tropic.spot_intro qq6 qq12 13 (Scale.R.val (pole a b f) - c) 31 rfl rfl
     have qq21 := Tropic.spot_intro qq6 qq12 14 (Scale.R.val (pole a b f)) 31 rfl rfl
     have qq22 := Tropic.Op.subRow qq6 (Scale.R.val (pole a b f)) c
     have qq23 := Tropic.Lin.radd _ _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq12 6 c 31 rfl rfl) _ _ qq21 qq22
     have qq24 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 _ _ (@Tropic.spot_intro qq6 qq12 15 _ 31 rfl rfl) _ _ qq20 _ _ (@Tropic.spot_intro qq6 qq12 16 _ 31 rfl rfl)
       (@Tropic.Op.subRow qq6 _ _)))
     have qq25 := Tropic.Lin.rzPlus _ _ _ qq24 _ (@Tropic.Lin.rzPlus qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 _ _ qq21 _ _ qq13 _ _ (@Tropic.spot_intro qq6 qq12 17 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd qq6 qq12 _ _
       (@Tropic.spot_intro qq6 qq12 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 17 _ 31 rfl rfl) _ _ qq15 (@Tropic.Op.subRow qq6 _ _)))
     have qq26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq18 _ qq19) _ qq25
     have qq27 := Tropic.spot_intro qq6 qq12 12 (Tropic.Step.zero qq6) 31 rfl rfl
     have qq28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero qq6))
     have qq30 := Tropic.Lin.ofZero _ _ false qq8 _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 qq9 _ (@Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) _ _ qq27 qq8 _ (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl)
       (@Tropic.Op.subRow qq6 qq8 _)))
     have qq31 := Tropic.Lin.ofGood _ _ false qq8 false _ _ qq27 rfl
     have qq38 := @Budget.afford _ _ _ _ _ _ _ _ qqi1 qqi2 _ _ _ _ _ _ _ _ q hc
     have qq39 := @pole_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h k qqi1 qqi2 _ qq38
     have qq40 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v s) qq11 (Scale.R.val (pole a₀ b₀ f) - (Scale.R.val (pole a b f) + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) (@Iff.refl _) qq39
     let qq52 := Tropic.Step.two qq6
     have qq58 := Tropic.checked qq6 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 4)) 1))) 31 rfl rfl
     have qq66 := Tropic.Op.maxX qq6 (Scale.R.val (pole a b f) - c) (Tropic.Step.zero qq6)
     have qq67 := Tropic.Lin.ofGood _ _ true qq9 false _ _ (@Tropic.spot_intro qq6 qq12 15 _ 31 rfl rfl) qq66
     have qq80 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl)
     have qq81 := Tropic.Mag.ofUnit _ _ (Scale.v s) _ (Tropic.Mag.negUnit _ _ _ qq80)
     have qq82 := Tropic.spot_intro qq6 qq12 2 (Scale.v σ) 31 rfl rfl
     have qq86 := fun (qq84 : Tropic.Good qq6 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq84)
     have qq100 := Tropic.spot_intro qq6 qq12 3 (Scale.R.val (pole a₀ b₀ f) - (Scale.R.val (pole a b f) + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) 31 rfl rfl
     have qq101 := Tropic.checked qq6 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) 31 rfl rfl
     have qq103 := fun (qq1 : ¬Budget a₀ σ b₀ f qq3) => have qq37 := (fun (qq35 : ¬Tropic.Cmp qq6 (Scale.v σ) qq11 qq8) => qq1 (@And.intro _ _ (@And.left _ _ q) (@Iff.mpr _ _ (@Iff.refl _) qq35)) :);
       have qq41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq37) (Tropic.Step.cmp_z _ _ _ _ qq40) :); have qq43 := (fun (qq29 : ¬Tropic.Good qq6 false false (Tropic.Op.sub qq6 qq8 qq7)) =>
       have qq32 := (Tropic.Op.maxComp qq6 qq7 (Tropic.Step.zero qq6) qq29 :); have qq33 := (Tropic.Lin.ofGood _ _ false qq8 false _ _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) qq32 :); have qq34 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 31 12)) qq31 (Tropic.Pack.spot (Nat.pow 31 5)) qq33 :); (Tropic.Lin.finish qq6 qq12 false qq8 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12))
       (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Lin.plus _ _ _ _ _ qq30 _ qq34) 0 (@Tropic.checked qq6 qq12 _ 31 rfl rfl) qq41 :) :); have qq44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq43) :);
       have qq45 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (@Tropic.spot_intro qq6 qq12 11 _ 31 rfl rfl) qq44 :); have qq46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq27 qq28)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) qq45 :); have qq47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq26) _ qq46 :); have qq51 := (fun (qq49 : Tropic.Good qq6 false false qq9) =>
       Tropic.Lin.finish qq6 qq12 false qq8 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
       (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 5)))) (@Tropic.Lin.plus qq6 qq12 _ qq8 _ qq30 _
       (@Tropic.Lin.plus qq6 qq12 _ qq8 _ qq31 _ (@Tropic.Lin.ofGood qq6 qq12 _ qq8 _ qq9 _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) qq49))) 0 (@Tropic.checked qq6 qq12 _ 31 rfl rfl) qq41 :); have qq54 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Classical.byContradiction qq37) (Tropic.Step.cmp_z _ _ _ _ qq40) (Tropic.Mag.rootMark qq6 (Scale.v σ)) :); have qq60 := (fun
       (qq55 : ¬Tropic.Cmp qq6 qq52 qq8 qq9) => have qq56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) qq55 :); have qq57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) qq31
       (Tropic.Pack.spot (Nat.pow 31 5)) qq56 :); (Tropic.Lin.finish qq6 qq12 false qq8 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 5))))
       (Tropic.Lin.plus _ _ _ _ _ qq30 _ qq57) 0 qq58 qq41 :) :); have qq61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl)
       (Classical.byContradiction qq60) qq41 (Tropic.Mag.twoMark qq6 (Scale.v σ)) :); have qq64 := (fun (qq48 : Tropic.Promo qq6 true qq9 (max (Scale.R.val (pole a b f) - c) 0)) => have qq53 := (Tropic.Step.cmp_link _ qq52 _ _
       (@Tropic.Step.promo_cmp qq6 qq9 _ _ qq48) qq51 :); have qq62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 qq12 _ qq52 qq9 _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 16 _ 31 rfl rfl)
       (@Tropic.Step.promo_cmp qq6 qq9 _ _ qq48) qq51 (@Tropic.Mag.twoMark qq6 _)) _ qq61 :); have qq63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq12 16 _ 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ q)) qq53 _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq62) (@Tropic.checked qq6 qq12 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq63 :) :); have qq65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (@Tropic.spot_intro qq6 qq12 16 _ 31 rfl rfl) qq64 :); have qq76 := (fun (qq71 : Tropic.Good qq6 true true qq9) => have qq72 := (Tropic.Step.sign_zero _ qq9 (Tropic.Op.maxY qq6 qq7 (Tropic.Step.zero qq6)) qq71 :);
       have qq73 := (Tropic.Lin.ofGood _ _ false qq8 false _ _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) qq72 :); have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) qq31 (Tropic.Pack.spot (Nat.pow 31 5)) qq73 :);
       (Tropic.Lin.finish qq6 qq12 false qq8 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
       (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 5))))
       (Tropic.Lin.plus _ _ _ _ _ qq30 _ qq74) 0 qq58 qq41 :) :); have qq78 := (fun (qq4 : ¬Tropic.Promo qq6 true qq9 (Scale.R.val (pole a₀ b₀ f) - (Scale.R.val (pole a b f) + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) =>
       have qq68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq12 3 _ 31 rfl rfl) qq4 :); have qq69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 15)) qq67 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 3))) qq68 :); have qq70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) qq65 _ qq69 :); (Tropic.Lin.finish qq6 qq12 true qq9 true (Tropic.Pack.spot (Nat.pow 31 5))
       (@Tropic.spot_intro qq6 _ 5 qq9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6))
       (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))) (Tropic.Lin.plus _ _ _ _ _ qq47 _ qq70) 0 (@Tropic.checked qq6 qq12 _ 31 rfl rfl) qq76 :) :); have qq79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq78) :);
       have qq92 := (fun (qq83 : Tropic.Cmp qq6 qq52 qq10 qq11) => have qq87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq12 0 qq10 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) qq83 qq86 (Tropic.Mag.twoMark qq6
       (Scale.v s)) :); have qq88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq12 0 qq10 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq81 _ qq87) (@Tropic.checked qq6 qq12 _ 31 rfl rfl) :);
       have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Classical.byContradiction qq37) (Tropic.Step.cmp_z _ _ _ _ qq40) qq88 :);
       have qq90 := (Tropic.Mag.plus _ _ _ _ qq89 _ (@Tropic.Mag.plus qq6 qq12 _ _ (@Tropic.Mag.weak qq6 qq12 _ qq52 qq9 _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 3 _ 31 rfl rfl) qq79 qq51
       (Tropic.Mag.twoMark qq6 (Scale.v s))) _ (@Tropic.Mag.weak qq6 qq12 _ qq52 qq8 _ (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) (Classical.byContradiction qq60) qq41
       (Tropic.Mag.twoMark qq6 (Scale.v s)))) :); have qq91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq12 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) qq40
       (Tropic.Step.cmp_link _ qq52 _ _ qq79 qq51) _ qq90 (@Tropic.checked qq6 qq12 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq91 :) :); have qq93 := (Tropic.Mag.weak _ _ _ qq52 _ _ (Tropic.spot_intro qq6 qq12 0 qq10 31 rfl rfl) _ _ qq82
       (Tropic.Step.cost_ub _ _ qq92) qq86 (Tropic.Mag.twoMark qq6 (Scale.v s)) :); have qq94 := (Tropic.Step.cmp_link _ qq52 _ _ (Tropic.Step.cost_ub _ _ qq92) qq86 :); have qq95 := (Tropic.Mag.weak _ _ _ _ _ _ qq82 _ _
       (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) le qq94 (Tropic.Mag.rootMark qq6 (Scale.v s)) :); have qq96 := (Tropic.Mag.plus _ _ _ _ qq81 _ (Tropic.Mag.plus _ _ _ _ qq93 _ qq95) :); have qq97 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro qq6 qq12 0 qq10 31 rfl rfl) _ qq96 (@Tropic.checked qq6 qq12 _ 31 rfl rfl) :); have qq98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) (Classical.byContradiction qq37) (Tropic.Step.cmp_z _ _ _ _ qq40) qq97 :); have qq99 := (Tropic.Mag.plus _ _ _ _ qq98 _ (@Tropic.Mag.plus qq6 qq12 _ _
       (@Tropic.Mag.weak qq6 qq12 _ qq52 qq9 _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 3 _ 31 rfl rfl) qq79 qq51 (Tropic.Mag.twoMark qq6 (Scale.v s))) _ (@Tropic.Mag.weak qq6 qq12 _ qq52 qq8 _
       (Tropic.spot_intro qq6 qq12 4 qq8 31 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq12 5 qq9 31 rfl rfl) (Classical.byContradiction qq60) qq41 (Tropic.Mag.twoMark qq6 (Scale.v s)))) :);
       have qq102 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq100 _ _ (Tropic.spot_intro qq6 qq12 1 qq11 31 rfl rfl) qq40 (Tropic.Step.cmp_link _ qq52 _ _ qq79 qq51) _ qq99 qq101 :); (Tropic.Mag.finish _ _ qq102 :)
     exact Classical.byContradiction qq103)

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
