-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.CapMesh
public import OAI.NumberTheory.RankCircuits.Flags.ShowOps

/-!
# Pairing and boundedness on points
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj

variable (V : C.Chart g)
variable {X Y Z T : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}
  {hz : Z.Fits g} {ht : T.Fits g}

def weight := V.read V.carrier.dim

theorem weight_eq : V.weight = V.read V.carrier.dim := Eq.refl _

theorem legalPoint_weight : Legal (@weight G g κ C) := by
  change Legal (fun v : C.Chart g => v.read' _ v.small_dim)
  exact fun I =>
          plot_fun fun J r x a =>
            Plot.app
              (Plot.app (Plot.app (legal_read' J) ‹Plot x›)
                (Plot.app (legal_dim J) (Plot.app (legal_carrier J) ‹Plot x›)))
              (plot_proof fun i => small_dim (x i))

def pairing (p q : V.Point) := V.read ((V.rep p).pair (V.rep q))

set_option maxHeartbeats 4000000 in
private theorem pairing_left (hz : Z.Fits g) (e : V.showFlag X hx = V.showFlag Y hy) :
    V.read (X.pair Z) = V.read (Y.pair Z) := by
  rw [V.read_eq (V.small_pair hx hz) (V.small_pair hy hz)]
  obtain ⟨_,_,m,h⟩ := hz.bound
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Flag.pair X Z - Flag.pair Y Z
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q9 := Scale.R.val (Scale.res G qi1)
   let q10 := qi1 - q9
   let q12 := Tropic.Step.two q5
   let q13 := Scale.R.val (Flag.d₁ X Y)
   let q14 := Scale.R.val V.unit
   let q15 := Scale.R.val (Flag.pair X Z) - Scale.R.val (Flag.pair Y Z)
   let q16 := Tropic.Op.inv q5 q14
   let q17 := q9 * q13
   let q18 := |Scale.R.val q2|
   let q19 := Tropic.Op.sub q5 q18 q15
   let q20 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => qi1) (Tropic.fork q5 2 (fun h => q13 / q14) fun h => q15)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => q16) fun h => Scale.R.val q2 / q14) (Tropic.fork q5 6 (fun h => q13) fun h => q9))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => q17) fun h => q18)
     (Tropic.fork q5 10 (fun h => q10) fun h => Tropic.Op.sub q5 q18 q17)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Op.neg q5 q15) fun h => Tropic.Step.zero q5) (Tropic.fork q5 14 (fun h => q19) fun h => Tropic.Op.sub q5 q18
     (Tropic.Op.neg q5 q15)))) }
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 10 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) (Tropic.Op.subRow q5 qi1 q9)
   have q22 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q24 := Tropic.spot_intro q5 q20 2 (q13 / q14) 25 rfl rfl
   have q28 := @Iff.mp (Scale.R.val |q2| ≤ Scale.R.val (Scale.res G qi1 * Flag.d₁ X Y)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q18 q17)) (Tropic.Op.leSub q5 q18 q17) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@Flag.box.pair_lip G κ C _ X Y Z qi1 h (@up G g κ C V qi1 m)))
   have q29 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) q28
   have q34 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 q19 _ (@Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (@Tropic.Op.subRow q5 q18 q15)))
   have q42 := fun (q38 : Tropic.Good q5 false false q14) => have q39 := (Iff.mpr (Tropic.Step.inv_good q5 q14 q16 rfl false false) q38 :); have q40 := (Iff.mp (Tropic.Step.inv_good q5 q14 q16 rfl true true)
     (Tropic.Step.of_zero _ _ true q39) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q40 :)
   have q43 := Tropic.Step.cmp_link q5 (Scale.v G) q14 q6 (@Scale.R.mod G V.unit) q42
   let q44 := Tropic.Mag.join q5 (Scale.v G) (Scale.v g)
   have q45 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q44)
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 q19 _ (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (@Tropic.Op.subRow q5 q18 q15))) _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 12 _ 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (@Tropic.Op.subRow q5 q18 _)))
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 12 _ 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 13 _ 25 rfl rfl)
     (@Tropic.Op.negRow q5 q15)) _ q54
   have q56 := Tropic.spot_intro q5 q20 13 (Tropic.Step.zero q5) 25 rfl rfl
   have q57 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q55) (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q56 q57)
   have q61 := Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) (@Tropic.Op.maxY q5 q15 _)
   have q83 := fun (q81 : Tropic.Good q5 false false q16) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q14 q16 rfl true true) (@Tropic.Step.of_zero q5 q16 _ q81))
   have q85 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl)
   have q86 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q85)
   have q93 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q44)
   have q106 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q85)
   have q136 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) (@Tropic.Op.maxX q5 q15 _)
   have q137 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q5 q20 15 _ 25 rfl rfl) (@Tropic.Op.maxY q5 q15 _)
   have q138 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 14)) q136 (Tropic.Pack.spot (Nat.pow 25 15)) q137
   have q139 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q18 _ q55) (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q56 q57)
   have q141 := fun (q135 : ¬Tropic.Good q5 true false q18) => Tropic.Lin.finish q5 q20 true q18 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 15))))
     (Tropic.Lin.plus _ _ _ _ _ q139 _ q138) 1 (@Tropic.checked q5 q20 _ 25 rfl rfl) q135
   have q188 := fun (q1 : ¬Tiny V q2) => have q66 := (fun (q65 : ¬Tropic.Cmp q5 (Scale.v g) q6 (Scale.R.val q2 / q14)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q65) :); have q68 := (fun (q64 : Tropic.Good q5 false false q15) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q43 (@Tropic.Step.prod_left q5 q15 q16 _ (@Tropic.Op.divRow q5 q15 q14) q64) :); have q87 := (Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.ofUnit q5 q20 q44 _
     (@Tropic.Mag.ofMul q5 q20 q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q16 _ (@Tropic.spot_intro q5 q20 4 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl) (@Tropic.Op.divRow q5 q15 q14)
     (@Tropic.Step.cmp_link q5 _ q6 _ (Classical.byContradiction q66) q43))) :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofMul q5 q20 q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q16 _
     (@Tropic.spot_intro q5 q20 4 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl) (@Tropic.Op.divRow q5 q15 q14) (@Tropic.Step.cmp_link q5 _ q6 _ (Classical.byContradiction q66) q43))) :); have q130 := (fun
     (q36 : Tropic.Cmp q5 q12 q15 q19) => have q70 := (fun (q63 : Tropic.Good q5 true true q19) => have q69 := (Tropic.Step.sign_zero _ q19 (@Tropic.Op.maxX q5 q15 _) q63 :); (Tropic.Step.cmp_link _ _ _ _ q36 q68 q69 :) :); have q72 := (fun
     (q53 : ¬Tropic.Promo q5 true q19 q18) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q53 :); have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))) q59 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.spot (Nat.pow 25 15)) q61 :); (Tropic.Lin.finish q5 q20 true q19 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9))) 2) (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q62) 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q72) :); have q75 := (fun (q49 : ¬Tropic.Promo q5 true q18 q17) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q29 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q18 _ (@Tropic.Lin.radd q5 q20 _ _
     (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q18 _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (@Tropic.Op.subRow q5 q18 q17))) _ q51 :); (Tropic.Lin.finish q5 q20 true q18 true
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) q52 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q73 :) :);
     have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q78 := (Tropic.Step.cmp_link _ q12 _ _ q77
     (Tropic.Step.cmp_link _ _ _ _ q36 q68) :); have q80 := (fun (q48 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ q12 _ _ q76 q78 (Tropic.Step.prod_right q5 q9 q13 q17 rfl q48) :); have q84 := (Tropic.Step.prod_nz q5 q13 q16
     (q13 / q14) (Tropic.Op.divRow q5 q13 q14) q80 q83 :); have q88 := (Tropic.Mag.ofUnit _ _ q44 _ (@Tropic.Mag.negUnit q5 q20 _ (@Tropic.Mag.ofMul q5 q20 q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q16 _
     (@Tropic.spot_intro q5 q20 4 q16 25 rfl rfl) _ _ q24 (Tropic.Op.divRow q5 q13 q14) q84)) :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q20 q44 _ q6 _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) _ _
     (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl) (Classical.byContradiction q66) q43 q45) _ q88 :); have q92 := (fun (q90 : Tropic.Good q5 false false q9) => Tropic.Step.cmp_link _ q12 _ _ q76 q78
     (Tropic.Step.prod_left q5 q9 q13 q17 rfl q90) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Scale.R.mod G (Scale.res G qi1)) q92 q93 :);
     have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 q44 _ (@Tropic.Mag.ofMul q5 q20 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q17 _
     (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q18 q17 q76 q78))) _ q94 :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q36 q68 (Tropic.Mag.twoMark q5 q44) :); have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.plus q5 q20 q44 _ (@Tropic.Mag.weak q5 q20 q44 q12 q19 _
     (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q18 _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q77 (Tropic.Step.cmp_link _ _ _ _ q36 q68) (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.weak q5 q20 q44 q12 q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q76 q78 (Tropic.Mag.twoMark q5 q44))) :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q89) _
     (Tropic.Mag.plus _ _ _ _ q95 _ q97) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@show_eq G g κ C V X Y hx hy) e)) q84 _ q98
     (@Tropic.checked q5 q20 _ 25 rfl rfl) :); have q101 := (fun (q37 : ¬Tropic.Cmp q5 (Scale.v G) qi1 q6) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q37) q45 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) q37 q43 _ q46
     (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q99) :) :); have q102 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qi1) (Classical.byContradiction q101) :); have q103 := (@Iff.mp _
     (¬Tropic.Cmp q5 (Scale.v G) q6 q10) (@Iff.refl _) q102 :); have q108 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q5 q20 _ (@Tropic.Mag.ofMul q5 q20 q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q16 _
     (@Tropic.spot_intro q5 q20 4 q16 25 rfl rfl) _ _ q24 (Tropic.Op.divRow q5 q13 q14) q84)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofMul q5 q20 q9 _
     (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q18 q17 q76 q78))) :);
     have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q20 _ _ q6 _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl) (Classical.byContradiction q66) q43
     (@Tropic.Mag.rootMark q5 _)) _ q109 :); have q111 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q77 (Tropic.Step.cmp_link _ _ _ _ q36 q68)
     (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q116 := (fun (q105 : Tropic.Cmp q5 q12 q9 qi1) => have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q5 q20 _ _ (@Tropic.Mag.weak q5 q20 _ q12 q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q76 q78 (Tropic.Mag.twoMark q5 (Scale.v g))) _ (@Tropic.Mag.weak q5 q20 _ q12 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) qi1 _
     (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) q105 q92 (Tropic.Mag.twoMark q5 (Scale.v g)))) :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q20 _ _ (@Tropic.Mag.weak q5 q20 _ _ qi1 _
     (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) q6 _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) m (@Tropic.Step.cmp_link q5 q12 q9 qi1 q105 q92) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q20 _ q12 q15 _
     (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q19 _ (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q36 q68 (@Tropic.Mag.twoMark q5 _))) _ q112 :); have q114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q110) _ q113 :);
     have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@show_eq G g κ C V X Y hx hy) e)) q84 _ q114 (@Tropic.checked q5 q20 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) q116 :); have q121 := (fun (q104 : ¬Tropic.Cmp q5 q12 q9 q10) =>
     have q118 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q20 10 q10 25 rfl rfl) q104 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) q117 (Tropic.Pack.spot
     (Nat.pow 25 10)) q118 :); (Tropic.Lin.finish q5 q20 false q9 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.spot (Nat.pow 25 10))))
     (Tropic.Lin.plus _ _ _ _ _ q22 _ q119) 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q92 :) :); have q122 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) q92 :); have q123 := (Tropic.Mag.strong _ _ q44 _ _ _ q24 _ _
     (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@show_eq G g κ C V X Y hx hy) e)) q84 :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q20 q44 _ q6 _
     (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl) (Classical.byContradiction q66) q43 q45) _ (Tropic.Mag.plus _ _ _ _ q88 _ q123) :); have q125 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q20 q44 _ (@Tropic.Mag.ofMul q5 q20 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) rfl
     (@Tropic.Step.cmp_link q5 q12 q18 q17 q76 q78))) _ q96 :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.plus q5 q20 q44 _ (@Tropic.Mag.weak q5 q20 q44 q12 q19 _ (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q77 (Tropic.Step.cmp_link _ _ _ _ q36 q68) (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.plus q5 q20 q44 _ (@Tropic.Mag.weak q5 q20 q44 q12 q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q76 q78 (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.weak q5 q20 q44 q12 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q10 _
     (Tropic.spot_intro q5 q20 10 q10 25 rfl rfl) (Classical.byContradiction q121) q92 (Tropic.Mag.twoMark q5 q44)))) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q124) _ q126 :);
     have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 10 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) q103 q122 _ q127 (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q128 q99) :) :); have q131 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q20 14 q19 25 rfl rfl) q130 :); have q134 := (fun (q33 : ¬Tropic.Cmp q5 q12 q15 q18) =>
     have q35 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q33 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q35 (Tropic.Pack.spot
     (Nat.pow 25 14)) q131 :); (Tropic.Lin.finish q5 q20 false q15 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 14))))
     (Tropic.Lin.plus _ _ _ _ _ q34 _ q132) 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q68 :) :); have q144 := (fun (q32 : Tropic.Good q5 true true q18) => have q142 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q141) q32 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q68 q142 :) :); have q146 := (fun (q26 : ¬Tropic.Promo q5 true q18 q17) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q29 :);
     have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q18 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 11 _ 25 rfl rfl) q17 _ (@Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (@Tropic.Op.subRow q5 q18 q17))) _ q30 :); (Tropic.Lin.finish q5 q20 true q18 true (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) q31 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q144 :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146) :); have q148 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q134) q68 :); have q150 := (fun (q25 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ q12 _ _ q147 q148 (Tropic.Step.prod_right q5 q9 q13 q17 rfl q25) :);
     have q151 := (Tropic.Step.prod_nz q5 q13 q16 (q13 / q14) (Tropic.Op.divRow q5 q13 q14) q150 q83 :); have q152 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q5 q20 _ (@Tropic.Mag.ofMul q5 q20 q13 _
     (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q16 _ (@Tropic.spot_intro q5 q20 4 q16 25 rfl rfl) _ _ q24 (Tropic.Op.divRow q5 q13 q14) q151)) :); have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q20 _ _ q6 _
     (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl) (Classical.byContradiction q66) q43 (@Tropic.Mag.rootMark q5 _)) _ q152 :); have q156 := (fun (q154 : Tropic.Good q5 false false q9) =>
     Tropic.Step.cmp_link _ q12 _ _ q147 q148 (Tropic.Step.prod_left q5 q9 q13 q17 rfl q154) :); have q162 := (fun (q23 : Tropic.Cmp q5 q12 q9 qi1) => have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) m (Tropic.Step.cmp_link _ _ _ _ q23 q156) (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q158 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofMul q5 q20 q9 _
     (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q18 q17 q147 q148))) _ q157 :);
     have q159 := (Tropic.Mag.plus _ _ _ _ q158 _ (@Tropic.Mag.plus q5 q20 _ _ (@Tropic.Mag.weak q5 q20 _ q12 q18 _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q147 q148
     (Tropic.Mag.twoMark q5 (Scale.v g))) _ (@Tropic.Mag.plus q5 q20 _ _ (@Tropic.Mag.weak q5 q20 _ q12 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) qi1 _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) q23 q156 (Tropic.Mag.twoMark q5
     (Scale.v g))) _ (@Tropic.Mag.weak q5 q20 _ q12 q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q18 _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (Classical.byContradiction q134) q68 (Tropic.Mag.twoMark q5 (Scale.v g))))) :);
     have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q153) _ q159 :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _
     (@show_eq G g κ C V X Y hx hy) e)) q151 _ q160 (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) q162 :);
     have q167 := (fun (q11 : ¬Tropic.Cmp q5 q12 q9 q10) => have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q20 10 q10 25 rfl rfl) q11 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 1))) q163 (Tropic.Pack.spot (Nat.pow 25 10)) q164 :); (Tropic.Lin.finish q5 q20 false q9 true (Tropic.Pack.spot (Nat.pow 25 7)) (@Tropic.spot_intro q5 _ 7 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))
     (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q165) 0 (@Tropic.checked q5 q20 _ 25 rfl rfl) q156 :) :); have q168 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) q156 :);
     have q169 := (Tropic.Mag.ofUnit _ _ q44 _ (@Tropic.Mag.negUnit q5 q20 _ (@Tropic.Mag.ofMul q5 q20 q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q16 _ (@Tropic.spot_intro q5 q20 4 q16 25 rfl rfl) _ _ q24
     (Tropic.Op.divRow q5 q13 q14) q151)) :); have q170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q20 q44 _ q6 _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 5 _ 25 rfl rfl)
     (Classical.byContradiction q66) q43 q45) _ q169 :); have q171 := (Tropic.Mag.strong _ _ q44 _ _ _ q24 _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@show_eq G g κ C V X Y hx hy) e)) q151 :);
     have q172 := (Tropic.Mag.plus _ _ _ _ q171 _ (@Tropic.Mag.ofUnit q5 q20 q44 _ (@Tropic.Mag.ofMul q5 q20 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q17 _
     (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q18 q17 q147 q148))) :); have q173 := (Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.plus q5 q20 q44 _ (@Tropic.Mag.weak q5 q20 q44 q12 q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q147 q148 (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.plus q5 q20 q44 _ (@Tropic.Mag.weak q5 q20 q44 q12 q9 _
     (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q20 10 q10 25 rfl rfl) (Classical.byContradiction q167) q156 (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.weak q5 q20 q44 q12 q15 _
     (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q18 _ (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (Classical.byContradiction q134) q68 (Tropic.Mag.twoMark q5 q44)))) :); have q174 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q87 _ q170) _ q173 :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Scale.R.mod G (Scale.res G qi1)) q156 q93 :);
     have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 q44 _ (@Tropic.Mag.ofMul q5 q20 q9 _ (Tropic.spot_intro q5 q20 7 q9 25 rfl rfl) q13 _ (@Tropic.spot_intro q5 q20 6 q13 25 rfl rfl) q17 _
     (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q18 q17 q147 q148))) _ q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.plus q5 q20 q44 _ (@Tropic.Mag.weak q5 q20 q44 q12 q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 8 q17 25 rfl rfl) q147 q148 (Tropic.Mag.twoMark q5 q44)) _ (@Tropic.Mag.weak q5 q20 q44 q12 q15 _ (Tropic.spot_intro q5 q20 3 q15 25 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 9 q18 25 rfl rfl) (Classical.byContradiction q134) q68 (Tropic.Mag.twoMark q5 q44))) :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q170) _ q178 :);
     have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@show_eq G g κ C V X Y hx hy) e)) q151 _ q179 (@Tropic.checked q5 q20 _ 25 rfl rfl) :);
     have q182 := (fun (q8 : ¬Tropic.Cmp q5 (Scale.v G) q6 q10) => have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 q6 25 rfl rfl) q8 q168 _ q174
     (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q180) :) :); have q184 := (fun (q3 : Tropic.Cmp q5 (Scale.v G) qi1 q6) => have q7 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G qi1) q3 :); (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q10) (@Iff.refl _) q7 (Classical.byContradiction q182) :) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 qi1 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 0 q6 25 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q184) q45 :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qi1 25 rfl rfl) q184 q43 _ q185
     (@Tropic.checked q5 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q180) :)
   exact Classical.byContradiction q188)

theorem pairing_show : V.pairing (V.showFlag X hx) (V.showFlag Y hy) = V.read (X.pair Y) := by
  rw [pairing, V.pairing_left (V.repFits _) (V.show_rep _),
    Flag.pair_comm,V.pairing_left hx (V.show_rep _),Flag.pair_comm]

theorem legalPoint_pairing : Legal (@pairing G g κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Point (x i)), Plot x_2 → Plot fun i => pairing (x i) (x_1 i) (x_2 i) from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv p hp q hq => (?_ : Plot fun i => pairing (v i) (p i) (q i))
  obtain ⟨x,l,m,rfl⟩ := exists_showFlag hp.asLegal
  obtain ⟨y,l',m',rfl⟩ := exists_showFlag hq.asLegal
  simp only [pairing_show]
  change Plot (fun i => (v i).read' _ ((v i).small_pair (m i) (m' i)))
  exact Plot.app
          (Plot.app (Plot.app (legal_read' I) hv)
            (Plot.app
              (Plot.app (Plot.app (Flag.legal_pair I) (Plot.app (legal_carrier I) hv))
                (Plot.app (l I) (plot_id I)))
              (Plot.app (l' I) (plot_id I))))
          (plot_proof fun i => small_pair (v i) (m i) (m' i))

variable (p q r s : V.Point)

theorem pairing_superadd : V.pairing p r + V.pairing q r ≤ V.pairing (p+q) r := by
  obtain ⟨x,m,rfl⟩ := V.show_surj p
  obtain ⟨y,n,rfl⟩ := V.show_surj q
  obtain ⟨z,k,rfl⟩ := V.show_surj r
  simp only [← show_add,pairing_show]
  have a := V.small_pair m k
  have b := V.small_pair n k
  rw [← V.read_add a b]
  exact V.read_mono (by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := Scale.R.val V.unit
                         let q6 := Tropic.Op.inv q4 q5
                         have q10 := fun (q2 : Tropic.Good q4 false false q5) => have q7 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q2 :); have q8 := (Iff.mp (Tropic.Step.inv_good q4 q5 q6 rfl true true)
                           (Tropic.Step.of_zero _ _ true q7) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                                    (@pos G κ C g V)) q8 :)
                         let q11 := Tropic.Step.one q4
                         have q12 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q11 (@Scale.R.mod G V.unit) q10
                         let q13 := Scale.R.val (Flag.pair y z)
                         let q15 := Tropic.Step.two q4
                         let q16 := Scale.R.val (Flag.pair x z)
                         let q17 := q16 + q13
                         let q18 := Scale.R.val (Flag.pair x z + Flag.pair y z) / q5
                         let q19 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q18) (Tropic.fork q4 2 (fun h => q17) fun h => q6)) (Tropic.fork q4 5
                           (Tropic.fork q4 4 (fun h => q13) fun h => q13 / q5) (Tropic.fork q4 6 (fun h => q16) fun h => q16 / q5)) }
                         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) (@Eq.refl (Hy ℝ) q17)
                         have q21 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzNeg _ _ _ q20)
                         have q28 := fun (q26 : Tropic.Good q4 false false q6) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp
                           (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q26))
                         have q36 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                         have q51 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                         have q53 := fun (q1 : ¬Small V (Flag.pair x z + Flag.pair y z)) => have q25 := (fun (q23 : Tropic.Good q4 false false q17) => have q24 := (Tropic.Step.prod_left q4 q17 q6 q18 (Tropic.Op.divRow q4 q17 q5) q23 :);
                           (Tropic.Step.cmp_z q4 (Scale.v g) q18 q11 q1 q24 :) :); have q38 := (fun (q22 : Tropic.Cmp q4 q15 q17 q16) => have q29 := (Tropic.Step.prod_nz q4 q16 q6 (q16 / q5) (Tropic.Op.divRow q4 q16 q5)
                           (Tropic.Step.cmp_link _ _ _ _ q22 q25) q28 :); have q30 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7
                           (q16 / q5) 13 rfl rfl) (Tropic.Op.divRow q4 q16 q5) q29 :); have q31 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q30) :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q19 _ _
                           (@Tropic.Mag.ofMul q4 q19 q17 _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) q6 _ (@Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) q18 _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl) (@Tropic.Op.divRow q4 q17 q5)
                           (@Tropic.Step.cmp_z q4 _ q18 q11 q1))) _ q31 :); have q33 := (Tropic.Mag.weak q4 q19 (Scale.v g) (Scale.v g) (q16 / q5) (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q4 q19 7 (q16 / q5) 13 rfl rfl) q11
                           (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) a q29 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) _ _
                           (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) q22 q25 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q35 := (Tropic.Mag.plus q4 q19 (Scale.v g) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 7)))) q33 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q32 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :) :);
                           have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) q38 :); have q43 := (fun (q14 : ¬Tropic.Cmp q4 q15 q17 q13) =>
                           have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) q14 :); have q41 := (Tropic.Lin.plus q4 q19 false q17 (Tropic.Pack.spot (Nat.pow 13 6)) q39 (Tropic.Pack.spot
                           (Nat.pow 13 4)) q40 :); (Tropic.Lin.finish q4 q19 false q17 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot
                           (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q41) 0 (@Tropic.checked q4 q19 _ 13 rfl rfl) q25 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q25 :);
                           have q45 := (Tropic.Step.prod_nz _ q13 _ (q13 / q5) (Tropic.Op.divRow q4 q13 q5) q44 q28 :); have q46 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) _ _
                           (Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 (q13 / q5) 13 rfl rfl) (Tropic.Op.divRow q4 q13 q5) q45 :); have q47 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
                           (Tropic.Mag.negUnit _ _ _ q46) :); have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl)
                           (Tropic.Op.divRow q4 q17 q5) (Tropic.Step.cmp_z q4 (Scale.v g) q18 q11 q1) :); have q49 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q47) _
                           (@Tropic.Mag.plus q4 q19 _ _ (@Tropic.Mag.weak q4 q19 _ _ _ _ (Tropic.spot_intro q4 q19 5 (q13 / q5) 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) b q45 (Tropic.Mag.rootMark q4 (Scale.v g))) _
                           (@Tropic.Mag.weak q4 q19 _ q15 q17 _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) q13 _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) (Classical.byContradiction q43) q25 (Tropic.Mag.twoMark q4 (Scale.v g)))) :);
                           have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl) q1 q12 _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
                         exact Classical.byContradiction q53)) (V.small_pair (m.add n) k) (Flag.pair_superadd ..)

theorem pairing_sort :
    V.pairing p q + V.pairing r s ≤
      V.pairing (p ⊓ r) (q ⊓ s) + V.pairing (p ⊔ r) (q ⊔ s) := by
  obtain ⟨x,m,rfl⟩ := V.show_surj p
  obtain ⟨y,n,rfl⟩ := V.show_surj q
  obtain ⟨z,k,rfl⟩ := V.show_surj r
  obtain ⟨t,f,rfl⟩ := V.show_surj s
  simp only [← show_inf,← show_sup,pairing_show]
  have a := V.small_pair m n
  have b := V.small_pair k f
  have c := V.small_pair (m.inf k) (n.inf f)
  have d := V.small_pair (m.sup k) (n.sup f)
  rw [← V.read_add a b,← V.read_add c d]
  exact V.read_mono (by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := Scale.R.val V.unit
                         let q6 := Tropic.Op.inv q4 q5
                         have q10 := fun (q2 : Tropic.Good q4 false false q5) => have q7 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q2 :); have q8 := (Iff.mp (Tropic.Step.inv_good q4 q5 q6 rfl true true)
                           (Tropic.Step.of_zero _ _ true q7) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                                    (@pos G κ C g V)) q8 :)
                         let q11 := Tropic.Step.one q4
                         have q12 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q11 (@Scale.R.mod G V.unit) q10
                         let q13 := Scale.R.val (Flag.pair z t)
                         let q15 := Tropic.Step.two q4
                         let q16 := Scale.R.val (Flag.pair x y)
                         let q17 := q16 + q13
                         let q18 := Scale.R.val (Flag.pair x y + Flag.pair z t) / q5
                         let q19 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q18) (Tropic.fork q4 2 (fun h => q17) fun h => q6)) (Tropic.fork q4 5
                           (Tropic.fork q4 4 (fun h => q13) fun h => q13 / q5) (Tropic.fork q4 6 (fun h => q16) fun h => q16 / q5)) }
                         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) (@Eq.refl (Hy ℝ) q17)
                         have q21 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzNeg _ _ _ q20)
                         have q28 := fun (q26 : Tropic.Good q4 false false q6) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (Iff.mp
                           (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.of_zero q4 q6 _ q26))
                         have q36 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                         have q51 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                         have q53 := fun (q1 : ¬Small V (Flag.pair x y + Flag.pair z t)) => have q25 := (fun (q23 : Tropic.Good q4 false false q17) => have q24 := (Tropic.Step.prod_left q4 q17 q6 q18 (Tropic.Op.divRow q4 q17 q5) q23 :);
                           (Tropic.Step.cmp_z q4 (Scale.v g) q18 q11 q1 q24 :) :); have q38 := (fun (q22 : Tropic.Cmp q4 q15 q17 q16) => have q29 := (Tropic.Step.prod_nz q4 q16 q6 (q16 / q5) (Tropic.Op.divRow q4 q16 q5)
                           (Tropic.Step.cmp_link _ _ _ _ q22 q25) q28 :); have q30 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7
                           (q16 / q5) 13 rfl rfl) (Tropic.Op.divRow q4 q16 q5) q29 :); have q31 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q30) :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q19 _ _
                           (@Tropic.Mag.ofMul q4 q19 q17 _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) q6 _ (@Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) q18 _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl) (@Tropic.Op.divRow q4 q17 q5)
                           (@Tropic.Step.cmp_z q4 _ q18 q11 q1))) _ q31 :); have q33 := (Tropic.Mag.weak q4 q19 (Scale.v g) (Scale.v g) (q16 / q5) (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q4 q19 7 (q16 / q5) 13 rfl rfl) q11
                           (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) a q29 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) _ _
                           (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) q22 q25 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q35 := (Tropic.Mag.plus q4 q19 (Scale.v g) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 7)))) q33 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q32 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :) :);
                           have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 6 q16 13 rfl rfl) q38 :); have q43 := (fun (q14 : ¬Tropic.Cmp q4 q15 q17 q13) =>
                           have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) q14 :); have q41 := (Tropic.Lin.plus q4 q19 false q17 (Tropic.Pack.spot (Nat.pow 13 6)) q39 (Tropic.Pack.spot
                           (Nat.pow 13 4)) q40 :); (Tropic.Lin.finish q4 q19 false q17 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot
                           (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q41) 0 (@Tropic.checked q4 q19 _ 13 rfl rfl) q25 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q25 :);
                           have q45 := (Tropic.Step.prod_nz _ q13 _ (q13 / q5) (Tropic.Op.divRow q4 q13 q5) q44 q28 :); have q46 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) _ _
                           (Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 (q13 / q5) 13 rfl rfl) (Tropic.Op.divRow q4 q13 q5) q45 :); have q47 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
                           (Tropic.Mag.negUnit _ _ _ q46) :); have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl)
                           (Tropic.Op.divRow q4 q17 q5) (Tropic.Step.cmp_z q4 (Scale.v g) q18 q11 q1) :); have q49 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q47) _
                           (@Tropic.Mag.plus q4 q19 _ _ (@Tropic.Mag.weak q4 q19 _ _ _ _ (Tropic.spot_intro q4 q19 5 (q13 / q5) 13 rfl rfl) q11 _ (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) b q45 (Tropic.Mag.rootMark q4 (Scale.v g))) _
                           (@Tropic.Mag.weak q4 q19 _ q15 q17 _ (Tropic.spot_intro q4 q19 2 q17 13 rfl rfl) q13 _ (Tropic.spot_intro q4 q19 4 q13 13 rfl rfl) (Classical.byContradiction q43) q25 (Tropic.Mag.twoMark q4 (Scale.v g)))) :);
                           have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q18 13 rfl rfl) q1 q12 _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
                         exact Classical.byContradiction q53)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := Flag.pair (x ⊓ z) (y ⊓ t) + Flag.pair (x ⊔ z) (y ⊔ t)
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Scale.R.val V.unit
                                                                    let q7 := Tropic.Op.inv q5 q6
                                                                    have q11 := fun (q3 : Tropic.Good q5 false false q6) => have q8 := (Iff.mpr (Tropic.Step.inv_good q5 q6 q7 rfl false false) q3 :); have q9 := (Iff.mp
                                                                      (Tropic.Step.inv_good q5 q6 q7 rfl true true) (Tropic.Step.of_zero _ _ true q8) :);
                                                                      (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (Iff.mp
                                                                         (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) q9 :)
                                                                    let q12 := Tropic.Step.one q5
                                                                    have q13 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q12 (@Scale.R.mod G V.unit) q11
                                                                    let q14 := Scale.R.val (Flag.pair (x ⊔ z) (y ⊔ t))
                                                                    let q16 := Tropic.Step.two q5
                                                                    let q17 := Scale.R.val (Flag.pair (x ⊓ z) (y ⊓ t))
                                                                    let q18 := q17 + q14
                                                                    let q19 := Scale.R.val q2 / q6
                                                                    let q20 := q14 / q6
                                                                    let q21 := q17 / q6
                                                                    let q22 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q19) (Tropic.fork q5 2 (fun h => q18)
                                                                                                       fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q14) fun h => q20) (Tropic.fork q5 6 (fun h => q17) fun h => q21)) }
                                                                    have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 6 q17 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q14 13 rfl rfl) _ _
                                                                      (Tropic.spot_intro q5 q22 2 q18 13 rfl rfl) (@Eq.refl (Hy ℝ) q18)
                                                                    have q24 := Tropic.Lin.ofZero _ _ false q18 _ (Tropic.Lin.rzNeg _ _ _ q23)
                                                                    have q31 := fun (q29 : Tropic.Good q5 false false q7) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5
                                                                      (Tropic.Step.zero q5) q6) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q6 q7 rfl true true) (@Tropic.Step.of_zero q5 q7 _ q29))
                                                                    have q39 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                                    have q54 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                                    have q56 := fun (q1 : ¬Small V q2) => have q28 := (fun (q26 : Tropic.Good q5 false false q18) => have q27 := (Tropic.Step.prod_left q5 q18 q7 q19
                                                                      (Tropic.Op.divRow q5 q18 q6) q26 :); (Tropic.Step.cmp_z q5 (Scale.v g) q19 q12 q1 q27 :) :); have q41 := (fun (q25 : Tropic.Cmp q5 q16 q18 q17) =>
                                                                      have q32 := (Tropic.Step.prod_nz q5 q17 q7 q21 (Tropic.Op.divRow q5 q17 q6) (Tropic.Step.cmp_link _ _ _ _ q25 q28) q31 :); have q33 := (Tropic.Mag.ofMul _ _ _ _
                                                                      (Tropic.spot_intro q5 q22 6 q17 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q21 13 rfl rfl)
                                                                      (Tropic.Op.divRow q5 q17 q6) q32 :); have q34 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q33) :); have q35 := (Tropic.Mag.plus _ _ _ _
                                                                      (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofMul q5 q22 q18 _ (Tropic.spot_intro q5 q22 2 q18 13 rfl rfl) q7 _ (@Tropic.spot_intro q5 q22 3 q7 13 rfl rfl) q19 _
                                                                      (Tropic.spot_intro q5 q22 1 q19 13 rfl rfl) (@Tropic.Op.divRow q5 q18 q6) (@Tropic.Step.cmp_z q5 _ q19 q12 q1))) _ q34 :); have q36 := (Tropic.Mag.weak q5 q22 (Scale.v g)
                                                                      (Scale.v g) q21 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q5 q22 7 q21 13 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 13 0))
                                                                      (Tropic.spot_intro q5 q22 0 q12 13 rfl rfl) c q32 (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q22 2 q18 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q17 13 rfl rfl) q25 q28 (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                                                      have q38 := (Tropic.Mag.plus q5 q22 (Scale.v g) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) q36
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q37 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q22 0 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q19 13 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q35 _ q38) q39 :);
                                                                      (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 6 q17 13 rfl rfl) q41 :); have q46 := (fun
                                                                      (q15 : ¬Tropic.Cmp q5 q16 q18 q14) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 4 q14 13 rfl rfl) q15 :);
                                                                      have q44 := (Tropic.Lin.plus q5 q22 false q18 (Tropic.Pack.spot (Nat.pow 13 6)) q42 (Tropic.Pack.spot (Nat.pow 13 4)) q43 :); (Tropic.Lin.finish q5 q22 false q18 false
                                                                      (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                                      (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q44) 0 (@Tropic.checked q5 q22 _ 13 rfl rfl) q28 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
                                                                      (Classical.byContradiction q46) q28 :); have q48 := (Tropic.Step.prod_nz _ q14 _ q20 (Tropic.Op.divRow q5 q14 q6) q47 q31 :); have q49 := (Tropic.Mag.ofMul _ _ _ _
                                                                      (Tropic.spot_intro q5 q22 4 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q20 13 rfl rfl)
                                                                      (Tropic.Op.divRow q5 q14 q6) q48 :); have q50 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q49) :); have q51 := (Tropic.Mag.ofMul _ _ _ _
                                                                      (Tropic.spot_intro q5 q22 2 q18 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q19 13 rfl rfl) (Tropic.Op.divRow q5 q18 q6)
                                                                      (Tropic.Step.cmp_z q5 (Scale.v g) q19 q12 q1) :); have q52 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q51 :); have q53 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q52 _ q50) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ _ q20 _ (Tropic.spot_intro q5 q22 5 q20 13 rfl rfl) q12 _
                                                                      (Tropic.spot_intro q5 q22 0 q12 13 rfl rfl) d q48 (Tropic.Mag.rootMark q5 (Scale.v g))) _ (@Tropic.Mag.weak q5 q22 _ q16 q18 _
                                                                      (Tropic.spot_intro q5 q22 2 q18 13 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 4 q14 13 rfl rfl) (Classical.byContradiction q46) q28 (Tropic.Mag.twoMark q5
                                                                      (Scale.v g)))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q12 13 rfl rfl) _ _
                                                                      (Tropic.spot_intro q5 q22 1 q19 13 rfl rfl) q1 q13 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                                    exact Classical.byContradiction q56)) (Flag.pair_sort ..)

theorem show_box {a} (x : X.box a) (m : g.Mod a) :
    V.constant (-g.res a) ≤ V.showFlag X hx ∧ V.showFlag X hx ≤ V.constant (g.res a) := by
  rw [← Scale.res_neg,← V.show_const m.neg (ma := V.up m.neg),
    ← V.show_const m (ma := V.up m)]
  obtain ⟨h,k⟩ := (Flag.within_iff _ _ _ (V.up m.neg) (V.up m)).mp x
  exact ⟨V.show_mono h,V.show_mono k⟩

private def price (X : V.carrier.Flag) (t : MeshIndex) : G.R :=
  G.res' _ (G.capMesh_mod t) + G.res G.v * V.rel (X.d₁ (X.clip _ (G.capMesh_mod t)))

set_option maxHeartbeats 4000000 in
private theorem cheap_cap {t} (e : g < G) (h : ∀ s, V.price X t ≤ V.price X s)
    (hx : X.Fits g) :
    g.Mod (G.capMesh t) ∧ V.Tiny (X.d₁ (X.clip _ (G.capMesh_mod t))) := by
  obtain ⟨b,n,m,w⟩ := hx.bound
  obtain ⟨j,p⟩ := G.capMesh_res_surject (x := G.res (b+1)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := b + 1
                                                                let q3 := Scale.res G q2
                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                let q7 := Tropic.Step.one q6
                                                                let q9 := Scale.R.val q3
                                                                let q14 := Tropic.Step.two q6
                                                                let q17 := q2 - q9
                                                                let q18 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q7) fun h => q2)) (Tropic.fork q6 4
                                                                  (Tropic.fork q6 3 (fun h => b) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }
                                                                have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 3 b 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q2 11 rfl rfl)
                                                                  (@Eq.refl (Hy ℝ) q2)
                                                                have q20 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                have q21 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q18 3 b 11 rfl rfl) n
                                                                have q25 := fun (q16 : ¬Tropic.Promo q6 true q7 q2) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q2 11 rfl rfl) q16 :);
                                                                  have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q22 :);
                                                                  (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q6 q18 _ 11 rfl rfl)
                                                                     (Tropic.Step.pos_one q6) :)
                                                                have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                                                have q34 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q25)
                                                                let q38 := Tropic.Mag.join q6 (Scale.v G) (Scale.v g)
                                                                have q39 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q38)
                                                                have q43 := Tropic.spot_intro q6 q18 4 (Scale.v G) 11 rfl rfl
                                                                have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl)
                                                                have q45 := Tropic.spot_intro q6 q18 5 (Tropic.Step.cost q6 (Scale.v G)) 11 rfl rfl
                                                                have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q38)
                                                                have q47 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) (Scale.v G) q7) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) e
                                                                have q48 := Tropic.Mag.weak _ _ _ q14 _ _ q43 _ _ q45 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q6 q38)
                                                                have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q45 q46) _ q48
                                                                have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q44) _ q49
                                                                have q57 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (Tropic.Lin.rzNeg _ _ _ q19) _ (@Tropic.Lin.radd q6 q18 q17 _
                                                                  (@Tropic.spot_intro q6 q18 0 q17 11 rfl rfl) q9 _ (@Tropic.spot_intro q6 q18 6 q9 11 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 2 q2 11 rfl rfl) (@Tropic.Op.subRow q6 q2 q9)))
                                                                have q68 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                                have q70 := fun (q1 : ¬0 ≤ q3) => have q11 := (fun (q8 : Tropic.Good q6 false false q9) => have q10 := (@Iff.mpr _ (Tropic.Good q6 true false q9) (@RTrop.le G 0 q3)
                                                                  (Tropic.Step.of_zero q6 q9 false q8) :); (q1 q10 :) :); have q12 := (Tropic.Step.cmp_link q6 (Scale.v G) q9 q7 (@Scale.R.mod G q3) q11 :);
                                                                  have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ q43 (@Iff.mp _ _ (@Iff.refl _) e) q12 _ q50
                                                                  (@Tropic.checked q6 q18 _ 11 rfl rfl) :); have q53 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q29 := (fun (q15 : Tropic.Cmp q6 q14 q2 q7) =>
                                                                  have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q15
                                                                  (Tropic.Step.cmp_link _ q14 _ _ q26 q12) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 _ 2 q2 11 rfl rfl) q4 q12 _ q27 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
                                                                  have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q29 :); have q36 := (fun (q13 : ¬Tropic.Cmp q6 q14 q2 b) =>
                                                                  have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 3 b 11 rfl rfl) q13 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 11 1))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _
                                                                  (@Tropic.Lin.radd q6 _ b _ (@Tropic.spot_intro q6 _ 3 b 11 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) q2 _
                                                                  (@Tropic.spot_intro q6 _ 2 q2 11 rfl rfl) rfl)) _ q32 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q6 _ 2 q2 11 rfl rfl)
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q33 0
                                                                  (@Tropic.checked q6 q18 _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_link _ q14 _ _ q26 q12) :);
                                                                  have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 b 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) m q37 q39 :);
                                                                  have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 b 11 rfl rfl) (Classical.byContradiction q36)
                                                                  (Tropic.Step.cmp_link _ q14 _ _ q26 q12) (Tropic.Mag.twoMark q6 q38) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 _ 2 q2 11 rfl rfl) q4 q12 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                  (Tropic.Mag.joinOut _ _ _ _ q42 q51) :) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q53) :); have q55 := (@Iff.mp _
                                                                  (¬Tropic.Cmp q6 (Scale.v G) q7 q17) (@Iff.refl _) q54 :); have q59 := (fun (q58 : Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 q3) q58) :);
                                                                  have q60 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (Tropic.spot_intro q6 q18 6 q9 11 rfl rfl) (Tropic.Step.sign_cover _ _ q59) :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q57
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q60 :); have q65 := (fun (q56 : ¬Tropic.Promo q6 true q7 q17) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                  (Tropic.spot_intro q6 q18 0 q17 11 rfl rfl) q56 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q21 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 11 0))) q62 :); (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q63) 0 (@Tropic.checked q6 q18 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :) :);
                                                                  have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :); have q67 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q18 0 q17 11 rfl rfl) q66 q12 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q6 q18 0 q17 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q55 (Tropic.Step.cmp_link _ q14 _ _ q66 q12) _ q67 q68 :);
                                                                  (Tropic.Mag.finish _ _ q69 :)
                                                                exact Classical.byContradiction q70)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                           let q2 := b + 1
                                                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                           let q6 := Tropic.Step.one q5
                                                                                                           have q9 := fun (q7 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                                                           have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) (Scale.v G) q6) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) e
                                                                                                           let q11 := Scale.R.val (Scale.res G (Scale.v G))
                                                                                                           let q12 := Scale.v G - q11
                                                                                                           have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                           let q14 := Tropic.Op.sub q5 2 (Scale.v G)
                                                                                                           let q15 := Scale.R.val (Scale.res G q2)
                                                                                                           let q16 := q2 - q15
                                                                                                           let q17 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12)
                                                                                                                                              (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v G)) (Tropic.fork q5 3 (fun h => q14)
                                                                                                                                              (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => Tropic.Op.sub q5 q15 q11)))
                                                                                                                                              (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q11) (Tropic.fork q5 7 (fun h => q15) fun h => 2))
                                                                                                             (Tropic.fork q5 9 (fun h => b) (Tropic.fork q5 10 (fun h => q2) fun h => q16))) }
                                                                                                           have q18 := Tropic.spot_intro q5 q17 2 (Scale.v G) 19 rfl rfl
                                                                                                           have q19 := Tropic.spot_intro q5 q17 4 (Tropic.Step.cost q5 (Scale.v G)) 19 rfl rfl
                                                                                                           let q20 := Tropic.Step.two q5
                                                                                                           have q21 := Tropic.Mag.weak _ _ _ q20 _ _ q18 _ _ q19 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                             (Tropic.Mag.twoMark q5 (Scale.v G))
                                                                                                           have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl)
                                                                                                             (@Tropic.Mag.rootMark q5 _)) _ q21
                                                                                                           have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                                                                                                             (@Tropic.spot_intro q5 _ 1 q6 19 rfl rfl))) _ q22
                                                                                                           have q25 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) (Scale.v G) q6) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (@Tropic.spot_intro q5 _ 1 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 19 rfl rfl) q3 q9 _ q23
                                                                                                             (@Tropic.checked q5 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
                                                                                                           have q26 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.v G)) (Classical.byContradiction q25)
                                                                                                           have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q26
                                                                                                           have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 0 q12 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 6 q11 19 rfl rfl) _ _ q18 (Tropic.Op.subRow q5 (Scale.v G) q11)
                                                                                                           have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _
                                                                                                             (@Tropic.spot_intro q5 q17 5 _ 19 rfl rfl) q11 _ (@Tropic.spot_intro q5 q17 6 q11 19 rfl rfl) q15 _
                                                                                                             (@Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) (@Tropic.Op.subRow q5 q15 q11))) _ q29
                                                                                                           have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.rscale q5 q17 _ _
                                                                                                             (@Tropic.spot_intro q5 q17 8 _ 19 rfl rfl) q6 _ (@Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
                                                                                                             (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q5 q17 8 _ 19 rfl rfl)
                                                                                                             (@Tropic.Op.subRow q5 _ _)))
                                                                                                           have q34 := fun (q32 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q32)
                                                                                                           have q35 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) (Classical.byContradiction q34)
                                                                                                           have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q35 2
                                                                                                           have q37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q31) _ q36
                                                                                                           have q44 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) n
                                                                                                           have q49 := fun (q43 : ¬Tropic.Promo q5 true q6 q2) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q44
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                             (@Tropic.Lin.ofZero q5 q17 _ q6 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 b _
                                                                                                             (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q2 _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) rfl))) _ q46 :);
                                                                                                             (Tropic.Lin.finish q5 q17 true q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q47 0 (@Tropic.checked q5 q17 _ 19 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                                                           have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                                                                                           have q58 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q49)
                                                                                                           let q62 := Tropic.Mag.join q5 (Scale.v G) (Scale.v g)
                                                                                                           have q63 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q62)
                                                                                                           have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl)
                                                                                                           have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q62 _ q67) _ (@Tropic.Mag.plus q5 q17 q62 _
                                                                                                             (@Tropic.Mag.marked q5 q17 q62 _ _ q19 (@Tropic.Mag.leftMark q5 q62 _ _ (Tropic.Mag.rootMark q5 q62))) _
                                                                                                             (@Tropic.Mag.weak q5 q17 q62 q20 _ _ q18 _ _ q19 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                             (Tropic.Mag.twoMark q5 q62)))
                                                                                                           have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ q18 q10 q9 _ q68
                                                                                                             (@Tropic.checked q5 q17 _ 19 rfl rfl)
                                                                                                           have q71 := fun (q40 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q53 := (fun (q42 : Tropic.Cmp q5 q20 q2 q6) =>
                                                                                                             have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q42 (Tropic.Step.cmp_link _ q20 _ _ q50 q9) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                                                             have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) q40 q9 _ q51 (@Tropic.checked q5 q17 _ 19 rfl rfl) :);
                                                                                                             (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q53 :); have q60 := (fun (q41 : ¬Tropic.Cmp q5 q20 q2 b) =>
                                                                                                             have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) q41 :);
                                                                                                             have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q54 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 9))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q2 _ (@Tropic.Lin.radd q5 q17 b _
                                                                                                             (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q2 _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) rfl)) _ q56 :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 10)) (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) q57 0
                                                                                                             (@Tropic.checked q5 q17 _ 19 rfl rfl) q58 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60)
                                                                                                             (Tropic.Step.cmp_link _ q20 _ _ q50 q9) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) m q61 q63 :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) (Classical.byContradiction q60)
                                                                                                             (Tropic.Step.cmp_link _ q20 _ _ q50 q9) (Tropic.Mag.twoMark q5 q62) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) q40 q9 _
                                                                                                             (Tropic.Mag.plus _ _ _ _ q64 _ q65) (@Tropic.checked q5 q17 _ 19 rfl rfl) :);
                                                                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q69) :)
                                                                                                           have q72 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q71)
                                                                                                           have q73 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q16) (@Iff.refl _) q72
                                                                                                           have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) rfl
                                                                                                           have q76 := Tropic.Lin.rzPlus _ _ _ q75 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q16 _
                                                                                                             (Tropic.spot_intro q5 q17 11 q16 19 rfl rfl) q15 _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) q2 _
                                                                                                             (Tropic.spot_intro q5 q17 10 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 q15)))
                                                                                                           have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.rscale q5 q17 _ _
                                                                                                             (@Tropic.spot_intro q5 q17 8 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
                                                                                                             (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) _ _ q18 _ _
                                                                                                             (@Tropic.spot_intro q5 q17 8 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                                                           have q83 := fun (q81 : Tropic.Cmp q5 q20 (Scale.v G) q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q17 _ _ q6 _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ q18 q10 q9 _ (@Tropic.Mag.weak q5 q17 _ q20 _ _ q18 q6 _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q81 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q5 (Scale.v g)))
                                                                                                             (@Tropic.checked q5 q17 _ 19 rfl rfl))
                                                                                                           have q84 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q83
                                                                                                           have q85 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q84 2
                                                                                                           have q90 := fun (q79 : ¬Tropic.Cmp q5 q20 (Scale.v G) q14) => have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                             (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) q79 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ q85 (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 3)) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (Scale.v G) _ q80) _ q87 :);
                                                                                                             (Tropic.Lin.finish q5 q17 false (Scale.v G) true (Tropic.Pack.spot (Nat.pow 19 2)) q18 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                (Tropic.Pack.spot (Nat.pow 19 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                                                (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2) (Tropic.Pack.spot (Nat.pow 19 3)))) q88 0
                                                                                                                (@Tropic.checked q5 q17 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :)
                                                                                                           have q91 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                           have q109 := fun (q38 : Tropic.Cmp q5 q20 q14 q15) => have q107 := (fun (q39 : Tropic.Cmp q5 q20 (Scale.v G) q15) =>
                                                                                                             have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                             (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q94 := (fun (q77 : Tropic.Cmp q5 q20 q15 q6) =>
                                                                                                             have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q77 (Tropic.Step.cmp_link _ _ _ _ q38 q91) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                                                                                             have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ q18 q10 q9 _
                                                                                                             (Tropic.Mag.plus _ _ _ _ q78 _ q92) (@Tropic.checked q5 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
                                                                                                             have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q94 :);
                                                                                                             have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 1))) q95 :); have q99 := (fun (q97 : Tropic.Cmp q5 q20 q15 b) => have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ q18 q10 q9 _ (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ _ b _
                                                                                                             (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) m (@Tropic.Step.cmp_link q5 q20 q15 b q97
                                                                                                             (Tropic.Step.cmp_link _ _ _ _ q38 q91)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.plus q5 q17 _ _ q78 _
                                                                                                             (@Tropic.Mag.weak q5 q17 _ q20 q15 _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) b _ (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) q97
                                                                                                             (Tropic.Step.cmp_link _ _ _ _ q38 q91) (Tropic.Mag.twoMark q5 (Scale.v g))))) (@Tropic.checked q5 q17 _ 19 rfl rfl) :);
                                                                                                             (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                             (Tropic.spot_intro q5 q17 9 b 19 rfl rfl) q99 :); have q104 := (fun (q74 : ¬Tropic.Cmp q5 q20 q15 q16) =>
                                                                                                             have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 11 q16 19 rfl rfl) q74 :);
                                                                                                             have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q100 (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 11)) q101 :); (Tropic.Lin.finish q5 q17 false q15 true (Tropic.Pack.spot (Nat.pow 19 7))
                                                                                                             (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 11))))
                                                                                                             (Tropic.Lin.plus _ _ _ _ _ q96 _ q102) 0 (@Tropic.checked q5 q17 _ 19 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q38 q91) :) :);
                                                                                                             have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.cmp_link _ _ _ _ q38 q91) :);
                                                                                                             have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 11 q16 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q73 q105 _ (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.strong q5 q17 _ _ q6 _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ q18 q10 q9) _ (@Tropic.Mag.plus q5 q17 _ _
                                                                                                             (@Tropic.Mag.weak q5 q17 _ q20 _ _ q18 q15 _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                             (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q17 _ q20 q15 _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) q16 _
                                                                                                             (Tropic.spot_intro q5 q17 11 q16 19 rfl rfl) (Classical.byContradiction q104) (Tropic.Step.cmp_link _ _ _ _ q38 q91)
                                                                                                             (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :);
                                                                                                             have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) _ _ q18 q107
                                                                                                             (Tropic.Step.cmp_link _ _ _ _ q38 q91) _ (@Tropic.Mag.plus q5 q17 q20 _ (@Tropic.Mag.weak q5 q17 q20 q20 _ _ q18 q14 _
                                                                                                             (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) (Classical.byContradiction q90) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                             (@Tropic.Mag.rootMark q5 q20)) _ (@Tropic.Mag.weak q5 q17 q20 q20 q14 _ (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) q15 _
                                                                                                             (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) q38 q91 (@Tropic.Mag.rootMark q5 q20))) (@Tropic.checked q5 q17 _ 19 rfl rfl) :);
                                                                                                             (Tropic.Mag.finish _ _ q108 :)
                                                                                                           have q110 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 7 q15 19 rfl rfl) q109
                                                                                                           have q121 := fun (q118 : Tropic.Good q5 true false q14) => have q119 := (Tropic.Step.sign_zero _ _ q118 (@Iff.mp _ _
                                                                                                             (@Tropic.Op.leSub q5 _ _) (@Scale.two_le G)) :);
                                                                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) (Tropic.Step.cmp_z _ _ _ _ q10) q119 :)
                                                                                                           have q125 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) _ _ q18 q83 q9
                                                                                                           have q127 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 3))))))) 19 rfl rfl
                                                                                                           have q129 := fun (q1 : ¬Scale.res G q2 ≤ Scale.res G (Scale.v G)) => have q113 := (fun (q111 : ¬Tropic.Good q5 true false
                                                                                                             (Tropic.Op.sub q5 q15 q11)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q15 q11)
                                                                                                             (@Tropic.Step.sign_cover q5 _ q111))) :); have q114 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                                                                             (@Tropic.spot_intro q5 q17 5 _ 19 rfl rfl) (Classical.byContradiction q113) :); have q123 := (fun
                                                                                                             (q28 : ¬Tropic.Promo q5 true q14 q12) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q5 q17 0 q12 19 rfl rfl) q28 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q114
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 7))) q110 _ q116 :); (Tropic.Lin.finish q5 q17 true q14 false (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                                             (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 0)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q117) 0 (@Tropic.checked q5 q17 _ 19 rfl rfl) q121 :) :);
                                                                                                             have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _
                                                                                                             (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q20 _ _ q18 q14 _ (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl)
                                                                                                             (Classical.byContradiction q90) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q5 (Scale.v G))) _
                                                                                                             (@Tropic.Mag.weak q5 q17 _ q20 q14 _ (Tropic.spot_intro q5 q17 3 q14 19 rfl rfl) q12 _
                                                                                                             (Tropic.spot_intro q5 q17 0 q12 19 rfl rfl) q124 q91 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
                                                                                                             have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q12 19 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q5 q17 1 q6 19 rfl rfl) q27 (Tropic.Step.cmp_link _ q20 _ _ q124 q91) _ q126 q127 :);
                                                                                                             (Tropic.Mag.finish _ _ q128 :)
                                                                                                           exact Classical.byContradiction q129))
  have q : G.capMesh j =ₐ[G.v] b+1 := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := Scale.capMesh G j
                                          let q3 := b + 1
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Tropic.Step.one q6
                                          let q8 := Scale.R.val (Scale.res G q2)
                                          let q9 := q2 - q8
                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@Scale.capMesh_mod G j))
                                          let q12 := Tropic.Step.two q6
                                          let q15 := Scale.R.val (Scale.res G q3)
                                          let q16 := q3 - q15
                                          let q17 := q2 - q3
                                          let q18 := Tropic.Op.sub q6 q8 q15
                                          let q19 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q16) (Tropic.fork q6 1 (fun h => q7) fun h => q17)) (Tropic.fork q6 3 (fun h => q3)
                                                                             (Tropic.fork q6 4 (fun h => b) fun h => Scale.v G))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 7 (fun h => q2)
                                            fun h => q18)) (Tropic.fork q6 9 (fun h => q15) (Tropic.fork q6 10 (fun h => q8) fun h => q9))) }
                                          have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 4 b 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q3 17 rfl rfl) (@Eq.refl (Hy ℝ) q3)
                                          have q21 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                          have q22 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q19 4 b 17 rfl rfl) n
                                          have q26 := fun (q14 : ¬Tropic.Promo q6 true q7 q3) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q3 17 rfl rfl) q14 :); have q24 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.spot (Nat.pow 17 4)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q23 :);
                                            (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q6 q19 _ 17 rfl rfl) (Tropic.Step.pos_one q6) :)
                                          have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
                                          have q28 := Tropic.Step.cmp_link _ q12 _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q10)
                                          have q36 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q26)
                                          let q40 := Tropic.Mag.join q6 (Scale.v G) (Scale.v g)
                                          have q41 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q40)
                                          have q45 := Tropic.spot_intro q6 q19 5 (Scale.v G) 17 rfl rfl
                                          have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl)
                                          have q47 := Tropic.spot_intro q6 q19 6 (Tropic.Step.cost q6 (Scale.v G)) 17 rfl rfl
                                          have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q40)
                                          have q49 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) (Scale.v G) q7) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) e
                                          have q50 := Tropic.Mag.weak _ _ _ q12 _ _ q45 _ _ q47 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q6 q40)
                                          have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q47 q48) _ q50
                                          have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q46) _ q51
                                          have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) _ _ q45 (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_z _ _ _ _ q10) _ q52
                                            (@Tropic.checked q6 q19 _ 17 rfl rfl)
                                          have q55 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q31 := (fun (q13 : Tropic.Cmp q6 q12 q3 q7) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q3 17 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) q13 q28 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 _ 3 q3 17 rfl rfl) q4 (Tropic.Step.cmp_z _ _ _ _ q10) _ q29 (@Tropic.checked q6 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :);
                                            have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) q31 :); have q38 := (fun (q11 : ¬Tropic.Cmp q6 q12 q3 b) =>
                                            have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 4 b 17 rfl rfl) q11 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q32
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ b _
                                            (@Tropic.spot_intro q6 _ 4 b 17 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 3 q3 17 rfl rfl) rfl)) _ q34 :); (Tropic.Lin.finish q6 q19 true q3 true
                                            (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q6 _ 3 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
                                            (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 17 4))))) q35 0 (@Tropic.checked q6 q19 _ 17 rfl rfl) q36 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q28 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q19 4 b 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) m q39 q41 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q3 17 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q19 4 b 17 rfl rfl) (Classical.byContradiction q38) q28 (Tropic.Mag.twoMark q6 q40) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 q3 17 rfl rfl) q4 (Tropic.Step.cmp_z _ _ _ _ q10) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43)
                                            (@Tropic.checked q6 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q53) :)
                                          have q56 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q55)
                                          have q57 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q56
                                          have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q2 17 rfl rfl)
                                            (Tropic.Op.subRow q6 q2 q3)
                                          have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 8 q18 17 rfl rfl) q15 _
                                            (@Tropic.spot_intro q6 q19 9 q15 17 rfl rfl) q8 _ (@Tropic.spot_intro q6 q19 10 q8 17 rfl rfl) (@Tropic.Op.subRow q6 q8 q15)))
                                          have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 q15 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q3 17 rfl rfl)
                                            (Tropic.Op.subRow q6 q3 q15)
                                          have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q9 _ (@Tropic.spot_intro q6 q19 11 q9 17 rfl rfl) q8 _ (@Tropic.spot_intro q6 q19 10 q8 17 rfl rfl) q2 _
                                            (Tropic.spot_intro q6 q19 7 q2 17 rfl rfl) (@Tropic.Op.subRow q6 q2 q8))) _ q61
                                          have q63 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q62)
                                          have q64 := @Iff.mp _ (Tropic.Good q6 false false q18) (Tropic.Op.eqSub q6 q8 q15) (@Iff.mp _ _ (@RTrop.eq G _ _) p)
                                          have q65 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q19 8 q18 17 rfl rfl) q64
                                          have q66 := Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.spot (Nat.pow 17 8)) q65
                                          have q80 := fun (q1 : ¬AlmostEq (Scale.v G) q2 q3) => have q69 := (fun (q68 : ¬Tropic.Cmp q6 (Scale.v G) q7 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q68) :); have q70 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q72 := (fun (q67 : Tropic.Cmp q6 q12 q17 q9) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q6 q19 11 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) q10 (Tropic.Step.cmp_link _ _ _ _ q67 q70) _ (@Tropic.Mag.plus q6 q19 _ _
                                            (@Tropic.Mag.weak q6 q19 _ _ q7 _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) q17 _ (Tropic.spot_intro q6 q19 2 q17 17 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q10)
                                            (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q19 _ q12 q17 _ (Tropic.spot_intro q6 q19 2 q17 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q19 11 q9 17 rfl rfl) q67 q70 (Tropic.Mag.twoMark q6
                                            (Scale.v G)))) (@Tropic.checked q6 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 11 q9 17 rfl rfl) q72 :);
                                            have q77 := (fun (q58 : ¬Tropic.Cmp q6 q12 q17 q16) => have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q19 0 q16 17 rfl rfl) q58 :); have q75 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.spot (Nat.pow 17 11)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q74 :); (Tropic.Lin.finish q6 q19 false q17 false (Tropic.Pack.spot (Nat.pow 17 2))
                                            (Tropic.spot_intro q6 q19 2 q17 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                            (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
                                            (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11))
                                            (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 9)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q75) 0 (@Tropic.checked q6 q19 _ 17 rfl rfl) q70 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q70 :);
                                            have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q57 q78 _ (@Tropic.Mag.plus q6 q19 _ _
                                            (@Tropic.Mag.weak q6 q19 _ _ q7 _ (Tropic.spot_intro q6 q19 1 q7 17 rfl rfl) q17 _ (Tropic.spot_intro q6 q19 2 q17 17 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q10)
                                            (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q19 _ q12 q17 _ (Tropic.spot_intro q6 q19 2 q17 17 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 0 q16 17 rfl rfl)
                                            (Classical.byContradiction q77) q70 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                          exact Classical.byContradiction q80)
  have w' : X.box (G.capMesh j) := w.mono (by (set_option backward.isDefEq.respectTransparency false in
                                               let qq2 := Scale.capMesh G j
                                               have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                               let qq6 := Tropic.Step.one qq5
                                               let qq7 := b + 1
                                               let qq8 := qq2 - qq7
                                               let qq9 := Tropic.Op.sub qq5 b qq2
                                               let qq10 : (Tropic.Basis qq5) := { base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq6) fun h => qq9)) (Tropic.fork qq5 3 (fun h => qq2)
                                                 (Tropic.fork qq5 4 (fun h => b) fun h => qq7)) }
                                               have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq10 4 b 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 1 qq6 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 5 qq7 13 rfl rfl) (@Eq.refl
                                                 (NSA.Obj.El (fixed ℝ)) qq7)
                                               have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq10 0 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 5 qq7 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 3 qq2 13 rfl rfl)
                                                 (Tropic.Op.subRow qq5 qq2 qq7)
                                               have qq13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq11) _ (Tropic.Lin.rzNeg _ _ _ qq12)
                                               have qq14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 _ _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 2 _ 13 rfl rfl) qq2 _ (@Tropic.spot_intro qq5 _ 3 qq2 13 rfl rfl) b _
                                                 (@Tropic.spot_intro qq5 _ 4 b 13 rfl rfl) (@Tropic.Op.subRow qq5 b qq2))) _ qq13
                                               have qq25 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq6 qq8) (@Iff.refl _) q
                                               let qq26 := Tropic.Step.two qq5
                                               have qq29 := Tropic.checked qq5 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                                               have qq31 := fun (qq1 : ¬b ≤ qq2) => have qq17 := (fun (qq15 : ¬Tropic.Good qq5 true false qq9) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 b qq2) (@Tropic.Step.sign_cover qq5 qq9 qq15)) :);
                                                 have qq18 := (Tropic.Lin.ofGood qq5 qq10 true qq6 false qq9 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro qq5 qq10 2 qq9 13 rfl rfl) (Classical.byContradiction qq17) :);
                                                 have qq23 := (fun (qq3 : ¬Tropic.Promo qq5 false qq6 qq8) => have qq19 := (Tropic.Lin.ofNotPromo qq5 qq10 qq6 false qq8 (Tropic.Pack.spot (Nat.pow 13 0))
                                                 (Tropic.spot_intro qq5 qq10 0 qq8 13 rfl rfl) qq3 :); have qq20 := (Tropic.Lin.plus qq5 qq10 true qq6 (Tropic.Pack.spot (Nat.pow 13 2)) qq18 (Tropic.Pack.spot (Nat.pow 13 0)) qq19 :);
                                                 have qq21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq14) _ qq20 :); (Tropic.Lin.finish qq5 qq10 true qq6 true (Tropic.Pack.spot (Nat.pow 13 1))
                                                 (@Tropic.spot_intro qq5 _ 1 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                 (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                 (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                 (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0)))) qq21 0
                                                 (@Tropic.checked qq5 qq10 _ 13 rfl rfl) (Tropic.Step.pos_one qq5) :) :); have qq24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq23) :);
                                                 have qq27 := (Tropic.Step.cmp_link _ qq26 _ _ qq24 (Tropic.Step.cmp_z _ _ _ _ qq25) :); have qq28 := (Tropic.Mag.weak _ _ _ qq26 _ _ (Tropic.spot_intro qq5 qq10 1 qq6 13 rfl rfl) _ _
                                                 (Tropic.spot_intro qq5 qq10 0 qq8 13 rfl rfl) qq24 (Tropic.Step.cmp_z _ _ _ _ qq25) (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro qq5 qq10 0 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 1 qq6 13 rfl rfl) qq25 qq27 _ qq28 qq29 :); (Tropic.Mag.finish _ _ qq30 :)
                                               exact Classical.byContradiction qq31))
  specialize h j; unfold price at h
  rw [w'.clip,Flag.d₁_self] at h
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Scale.capMesh G t
   have qq3 := @Scale.capMesh_mod G t
   let qq4 := Flag.d₁ X (Flag.clip X qq2 qq3)
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := Tropic.Step.one qq7
   let qq10 := Scale.R.val V.unit
   let qq11 := Tropic.Op.inv qq7 qq10
   have qq12 := Tropic.Step.inv_good qq7 qq10 qq11 rfl false false
   have qq15 := fun (qq9 : Tropic.Good qq7 false false qq10) => have qq13 := (Iff.mp (Tropic.Step.inv_good qq7 qq10 qq11 rfl true true) (Tropic.Step.of_zero _ _ true (Iff.mpr qq12 qq9)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq10) (¬Tropic.Good qq7 true true qq10) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) qq10) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) qq13 :)
   have qq16 := Tropic.Step.cmp_link qq7 (Scale.v G) qq10 qq8 (@Scale.R.mod G V.unit) qq15
   have qq17 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v g) (Scale.v G) qq8) (Iff.refl (¬Grow (Scale.v g) (Scale.v G) 1)) e
   let qq18 := Tropic.Step.two qq7
   let qq19 := Scale.R.val (Scale.res G (Scale.v G))
   have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq21 := Tropic.Op.sub qq7 2 (Scale.v G)
   let qq22 := Scale.R.val qq4
   let qq23 := qq22 / qq10
   let qq24 := qq19 * Scale.R.val (rel V qq4)
   let qq25 := qq2 - Scale.R.val (Scale.res G qq2)
   let qq26 := qq19 * Scale.R.val (rel V 0)
   have qq27 := @Scale.capMesh_mod G j
   let qq28 := b + 1
   let qq29 := qq28 - Scale.R.val (Scale.res G qq28)
   let qq30 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq10
   let qq31 := Scale.capMesh G j - Scale.R.val (Scale.res G (Scale.capMesh G j))
   let qq32 : (Tropic.Basis qq7) := { base := 31, env := Tropic.fork qq7 12 (Tropic.fork qq7 5 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => Scale.v G - qq19) (Tropic.fork qq7 1 (fun h => qq8) fun h => Scale.v G)) (Tropic.fork qq7 3
                                        (fun h => qq21) (Tropic.fork qq7 4 (fun h => Tropic.Step.cost qq7 (Scale.v G)) fun h => 2))) (Tropic.fork qq7 8 (Tropic.fork qq7 6 (fun h => qq19) (Tropic.fork qq7 7 (fun h => qq23) fun h => qq24))
                                        (Tropic.fork qq7 10 (Tropic.fork qq7 9 (fun h => b) fun h => qq25) (Tropic.fork qq7 11 (fun h => Scale.R.val (Scale.res G qq2)) fun h => Scale.R.val (Scale.res' G qq2 qq3) + Scale.R.val (Scale.res G
                                        (Scale.v G) * rel V qq4))))) (Tropic.fork qq7 19 (Tropic.fork qq7 15 (Tropic.fork qq7 13 (fun h => Scale.R.val (Scale.res G (Scale.capMesh G j))) (Tropic.fork qq7 14 (fun h => qq26) fun h =>
     Scale.R.val (Scale.res' G (Scale.capMesh G j) qq27) + Scale.R.val (Scale.res G (Scale.v G) * rel V 0))) (Tropic.fork qq7 17 (Tropic.fork qq7 16 (fun h => Tropic.Op.sub qq7 (Scale.R.val (Scale.res' G qq2 qq3) + Scale.R.val (Scale.res G
     (Scale.v G) * rel V qq4)) (Scale.R.val (Scale.res' G (Scale.capMesh G j) qq27) + Scale.R.val (Scale.res G (Scale.v G) * rel V 0))) fun h => Tropic.Op.sub qq7 (Scale.R.val (Scale.res G (Scale.capMesh G j))) (Scale.R.val
     (Scale.res G qq28))) (Tropic.fork qq7 18 (fun h => Scale.R.val (Scale.res G qq28)) fun h => qq28))) (Tropic.fork qq7 22 (Tropic.fork qq7 20 (fun h => qq2) (Tropic.fork qq7 21 (fun h => qq29) fun h => qq30)) (Tropic.fork qq7 24
     (Tropic.fork qq7 23 (fun h => qq11) fun h => Scale.capMesh G j - qq28) (Tropic.fork qq7 25 (fun h => Scale.capMesh G j) fun h => qq31)))) }
   have qq33 := Tropic.spot_intro qq7 qq32 2 (Scale.v G) 31 rfl rfl
   have qq34 := Tropic.spot_intro qq7 qq32 4 (Tropic.Step.cost qq7 (Scale.v G)) 31 rfl rfl
   have qq35 := Tropic.Mag.weak _ _ _ qq18 _ _ qq33 _ _ qq34 (Tropic.Step.cost_lb qq7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ qq17) (Tropic.Mag.twoMark qq7 (Scale.v G))
   have qq36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ _ _ _ (@Tropic.spot_intro qq7 _ 4 _ 31 rfl rfl) (@Tropic.Mag.rootMark qq7 _)) _ qq35
   have qq37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ (@Tropic.spot_intro qq7 _ 1 qq8 31 rfl rfl))) _ qq36
   have qq39 := fun (qq5 : ¬Tropic.Cmp qq7 (Scale.v G) (Scale.v G) qq8) => have qq38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 1 qq8 31 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 2 _ 31 rfl rfl) qq5 qq16 _ qq37
     (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq38 :)
   have qq40 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.v G)) (Classical.byContradiction qq39)
   have qq41 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq8 (Scale.v G - qq19)) (@Iff.refl _) qq40
   have qq43 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq32 5 2 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
   have qq44 := Tropic.Lin.rzPlus _ _ _ qq43 _ (@Tropic.Lin.rzPlus qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 qq21 _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) _ _ qq33 _ _ (Tropic.spot_intro qq7 qq32 5 2 31 rfl rfl)
     (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.radd qq7 qq32 _ _ (@Tropic.spot_intro qq7 qq32 0 _ 31 rfl rfl) qq19 _ (@Tropic.spot_intro qq7 qq32 6 qq19 31 rfl rfl) _ _ qq33 (@Tropic.Op.subRow qq7 _ qq19)))
   have qq47 := fun (qq45 : ¬Tropic.Good qq7 true false qq8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq45)
   have qq48 := Tropic.Lin.ofGood _ _ _ qq21 _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (Classical.byContradiction qq47)
   have qq49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) qq48 2
   have qq50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq21 _ qq44) _ qq49
   have qq53 := Tropic.spot_intro qq7 qq32 24 (Scale.capMesh G j - qq28) 31 rfl rfl
   have qq54 := Tropic.spot_intro qq7 qq32 25 (Scale.capMesh G j) 31 rfl rfl
   have qq55 := Tropic.Lin.radd _ _ _ _ qq53 _ _ (Tropic.spot_intro qq7 qq32 19 qq28 31 rfl rfl) _ _ qq54 (Tropic.Op.subRow qq7 (Scale.capMesh G j) qq28)
   have qq56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 _ _ (@Tropic.spot_intro qq7 qq32 17 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq32 18 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq32 13 _ 31 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ qq55
   have qq57 := Tropic.spot_intro qq7 qq32 18 (Scale.R.val (Scale.res G qq28)) 31 rfl rfl
   have qq58 := Tropic.Op.subRow qq7 qq28 (Scale.R.val (Scale.res G qq28))
   have qq59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) _ _ qq57 _ _ (Tropic.spot_intro qq7 qq32 19 qq28 31 rfl rfl) qq58
   have qq60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 qq31 _ (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq32 13 _ 31 rfl rfl) _ _ qq54
     (@Tropic.Op.subRow qq7 _ _))) _ qq59
   have qq61 := Tropic.Lin.ofZero _ _ true qq29 _ (Tropic.Lin.rzPlus _ _ _ qq56 _ qq60)
   have qq62 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) (@Iff.mp _ _ (@RTrop.eq G _ _) p))
   have qq63 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (@Tropic.spot_intro qq7 qq32 17 _ 31 rfl rfl) qq62
   have qq64 := Tropic.Lin.plus _ _ _ _ _ qq61 (Tropic.Pack.spot (Nat.pow 31 17)) qq63
   have qq67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 _ _ (@Tropic.spot_intro qq7 qq32 11 _ 31 rfl rfl) qq24 _ (@Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq32 12 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 _ _ (@Tropic.spot_intro qq7 qq32 13 _ 31 rfl rfl) qq26 _ (@Tropic.spot_intro qq7 qq32 14 qq26 31 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq32 15 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd qq7 qq32 _ _ (@Tropic.spot_intro qq7 qq32 16 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq32 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq32 12 _ 31 rfl rfl)
     (@Tropic.Op.subRow qq7 _ _)))
   have qq68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 _ _ (@Tropic.spot_intro qq7 qq32 17 _ 31 rfl rfl) _ _ qq57 _ _ (@Tropic.spot_intro qq7 qq32 13 _ 31 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _
     (@Tropic.Lin.radd qq7 qq32 b _ (@Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq28 _ (Tropic.spot_intro qq7 qq32 19 qq28 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus qq7 qq32 _
     (@Tropic.Lin.radd qq7 qq32 qq25 _ (@Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq32 11 _ 31 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) (@Tropic.Op.subRow qq7 qq2 _)) _
     (@Tropic.Lin.rzNeg qq7 qq32 _ qq59))
   have qq69 := Tropic.Lin.ofZero _ _ true qq2 _ (Tropic.Lin.rzPlus _ _ _ qq67 _ qq68)
   have qq77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl)
   have qq80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq32 _ qq43) _ (@Tropic.Lin.rzNeg qq7 qq32 _ (@Tropic.Lin.radd qq7 qq32 qq21 _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) _ _ qq33 _ _
     (Tropic.spot_intro qq7 qq32 5 2 31 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
   have qq83 := fun (qq81 : Tropic.Cmp qq7 qq18 (Scale.v G) qq8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut qq7 qq32 _ _ qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq17 qq16 _
     (@Tropic.Mag.weak qq7 qq32 _ qq18 _ _ qq33 qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq81 (Tropic.Step.cmp_z _ _ _ _ qq17) (@Tropic.Mag.twoMark qq7 _)) (@Tropic.checked qq7 qq32 _ 31 rfl rfl))
   have qq84 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq83
   have qq85 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) qq84 2
   have qq90 := fun (qq79 : ¬Tropic.Cmp qq7 qq18 (Scale.v G) qq21) => have qq86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) qq79 :); have qq87 := (Tropic.Lin.plus _ _ _ _ _ qq85
     (Tropic.Pack.spot (Nat.pow 31 3)) qq86 :); have qq88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (Scale.v G) _ qq80) _ qq87 :);
     (Tropic.Lin.finish qq7 qq32 false (Scale.v G) true (Tropic.Pack.spot (Nat.pow 31 2)) qq33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 5)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) 2) (Tropic.Pack.spot (Nat.pow 31 3)))) qq88 0 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq17) :)
   have qq91 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq90) (Tropic.Step.cmp_z _ _ _ _ qq17)
   have qq96 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ qq77
   have qq98 := Tropic.Mag.weak _ _ _ _ _ _ qq33 _ _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) (Classical.byContradiction qq90) (Tropic.Step.cmp_z _ _ _ _ qq17) (Tropic.Mag.twoMark qq7 (Scale.v g))
   have qq105 := Tropic.Lin.ofGood _ _ true qq24 false _ _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) (@Scale.capMesh_nonneg G t)
   have qq114 := Tropic.Op.scaleMul _ _ _ qq30 _ _ (Tropic.Op.divRow qq7 (Tropic.Step.zero qq7) qq10) (Tropic.Op.zeroRow qq7)
   have qq115 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq32 22 qq30 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 23 qq11 31 rfl rfl) _ _ qq114
   have qq116 := Tropic.Lin.ofZero _ _ false qq30 _ (Tropic.Lin.rzNeg _ _ _ qq115)
   have qq118 := fun (qq113 : ¬Tropic.Good qq7 false false qq30) => Tropic.Lin.finish qq7 qq32 false qq30 true (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.spot_intro qq7 qq32 22 qq30 31 rfl rfl) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 23)) 0)))) qq116 0 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) qq113
   have qq119 := Tropic.Step.prod_right qq7 qq19 qq30 qq26 rfl (Classical.byContradiction qq118)
   have qq120 := Tropic.Lin.ofGood _ _ _ qq24 _ _ _ (Tropic.spot_intro qq7 qq32 14 qq26 31 rfl rfl) (Tropic.Step.of_zero qq7 qq26 true qq119)
   have qq121 := Tropic.spot_intro qq7 qq32 16 (Tropic.Op.sub qq7 (Scale.R.val (Scale.res' G qq2 qq3) + Scale.R.val (Scale.res G (Scale.v G) * rel V qq4)) (Scale.R.val (Scale.res' G (Scale.capMesh G j) qq27) + Scale.R.val (Scale.res G
     (Scale.v G) * rel V 0))) 31 rfl rfl
   have qq122 := @Iff.mp (Scale.R.val (Scale.res' G qq2 qq3 + Scale.res G (Scale.v G) * rel V qq4) ≤ Scale.R.val (Scale.res' G (Scale.capMesh G j) qq27 + Scale.res G (Scale.v G) * rel V 0)) (Tropic.Good qq7 true true (Tropic.Op.sub qq7
     (Scale.R.val (Scale.res' G qq2 qq3) + Scale.R.val (Scale.res G (Scale.v G) * rel V qq4)) (Scale.R.val (Scale.res' G (Scale.capMesh G j) qq27) + Scale.R.val (Scale.res G (Scale.v G) * rel V 0)))) (@Tropic.Op.leSub qq7 _ _) (@Iff.mp _ _
     (@RTrop.le G _ _) h)
   have qq123 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) qq120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Lin.ofGood _ _ _ qq24 _ _ _ qq121 qq122)
   have qq124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) (@Iff.mp _ _ (@RTrop.eq G _ _) p))
   have qq125 := Tropic.Lin.ofGood _ _ _ qq24 _ _ _ (@Tropic.spot_intro qq7 qq32 17 _ 31 rfl rfl) qq124
   have qq128 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq7 (Scale.v G) (Scale.v g)) _ qq77
   have qq129 := Tropic.Mag.rootMark qq7 (Tropic.Mag.join qq7 (Scale.v G) (Scale.v g))
   have qq132 := Tropic.Mag.strong _ _ (Tropic.Mag.join qq7 (Scale.v G) (Scale.v g)) _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq83 qq16
   have qq133 := Tropic.Mag.twoMark qq7 (Tropic.Mag.join qq7 (Scale.v G) (Scale.v g))
   have qq134 := Tropic.Mag.weak _ _ _ _ _ _ qq33 _ _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) (Classical.byContradiction qq90) (Tropic.Step.cmp_z _ _ _ _ qq17) qq133
   have qq140 := Tropic.Mag.plus _ _ _ _ qq128 _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.marked qq7 qq32 _ _ _ qq34 (@Tropic.Mag.leftMark qq7 _ _ _ qq129)) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 _ _ qq33 _ _ qq34 (Tropic.Step.cost_lb qq7
     (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ qq17) qq133))
   have qq141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq17 qq16 _ qq140 (@Tropic.checked qq7 qq32 _ 31 rfl rfl)
   have qq155 := fun (qq153 : ¬Tropic.Good qq7 true false qq11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq10) (¬Tropic.Good qq7 true true qq10) (Tropic.Op.ltNot qq7 (Tropic.Step.zero qq7) qq10) (Iff.mp
     (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good qq7 qq10 qq11 rfl true true) (@Tropic.Step.sign_cover qq7 qq11 qq153))
   have qq156 := Tropic.Step.prod_sign qq7 qq22 qq11 qq23 (Tropic.Op.divRow qq7 qq22 qq10) false false (@Iff.mp _ _ (@RTrop.le G _ qq4) (@Flag.d₁_nonneg G κ C _ X _)) (Classical.byContradiction qq155)
   have qq179 := Iff.refl (¬Grow (Scale.v g) 1 (Scale.R.val (rel V qq4)))
   have qq194 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq7 qq32 14 qq26 31 rfl rfl) (Tropic.Step.of_zero qq7 qq26 true qq119)
   have qq195 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) qq194 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (@Tropic.Lin.ofGood qq7 qq32 _ qq2 _ _ _ qq121 qq122)
   have qq224 := Tropic.spot_intro qq7 qq32 0 (Scale.v G - qq19) 31 rfl rfl
   have qq229 := fun (qq226 : Tropic.Good qq7 true false qq21) => have qq227 := (Tropic.Step.sign_zero _ _ qq226 (@Iff.mp _ _ (@Tropic.Op.leSub qq7 _ _) (@Scale.two_le G)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq90) (Tropic.Step.cmp_z _ _ _ _ qq17) qq227 :)
   have qq233 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq17 qq16
   have qq235 := Tropic.checked qq7 qq32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have qq237 := fun (qq1 : ¬(Scale.Mod g qq2 ∧ Tiny V qq4)) => have qq222 := (fun (qq51 : Tropic.Promo qq7 true qq21 qq19) => have qq92 := (Tropic.Step.cmp_link _ qq18 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq51) qq91 :);
     have qq135 := (Tropic.Mag.weak _ _ _ qq18 _ _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 6 qq19 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq51) qq91 qq133 :); have qq152 := (fun
     (qq150 : ¬Tropic.Good qq7 true false qq19) => Tropic.Step.promo_sign _ _ _ _ qq51 (Tropic.Step.sign_cover _ _ qq150) :); have qq157 := (Tropic.Step.prod_sign qq7 qq19 qq23 qq24 rfl false false
     (Classical.byContradiction qq152) qq156 :); have qq178 := (fun (qq72 : Tropic.Cmp qq7 (Scale.v g) qq8 qq23) => have qq78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq32 7 qq23 31 rfl rfl) qq72 qq16 (Tropic.Mag.rootMark qq7 (Scale.v g)) :); have qq93 := (Tropic.Step.prod_nz qq7 qq19 qq23 qq24 rfl qq92 (Tropic.Step.cmp_link _ _ _ _ qq72 qq16) :);
     have qq94 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq32 6 qq19 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 7 qq23 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) rfl qq93 :);
     have qq95 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq94) :); have qq97 := (Tropic.Mag.plus _ _ _ _ qq78 _ qq95 :); have qq102 := (fun (qq76 : Tropic.Cmp qq7 qq18 qq24 qq8) =>
     have qq99 := (Tropic.Mag.plus _ _ _ _ qq98 _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq21 _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) qq19 _ (Tropic.spot_intro qq7 qq32 6 qq19 31 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq51) qq91 (Tropic.Mag.twoMark qq7 (Scale.v g))) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq24 _ (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq76 qq93
     (Tropic.Mag.twoMark qq7 (Scale.v g)))) :); have qq100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq97) _ qq99 :); have qq101 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq17 qq16 _ qq100 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq101 :) :); have qq103 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq102 :); have qq104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq32 _ qq24 _ (Tropic.Lin.rzPlus _ _ _ qq67 _ qq68)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 1))) qq103 :); have qq110 := (fun (qq106 : Tropic.Cmp qq7 qq18 qq24 b) => have qq107 := (Tropic.Mag.plus _ _ _ _ qq96 _ (@Tropic.Mag.plus qq7 qq32 _ _ qq78 _ (@Tropic.Mag.weak qq7 qq32 _ _ b _
     (Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) m (@Tropic.Step.cmp_link qq7 qq18 qq24 b qq106 qq93) (Tropic.Mag.rootMark qq7 (Scale.v g)))) :);
     have qq108 := (Tropic.Mag.plus _ _ _ _ qq107 _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.plus qq7 qq32 _ _ qq95 _ qq98) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq21 _
     (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) qq19 _ (Tropic.spot_intro qq7 qq32 6 qq19 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq51) qq91 (Tropic.Mag.twoMark qq7 (Scale.v g))) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq24 _
     (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) b _ (Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq106 qq93 (Tropic.Mag.twoMark qq7 (Scale.v g))))) :); have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq17 qq16 _ qq108 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq109 :) :); have qq111 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq110 :); have qq112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 20)) qq105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) qq111 :);
     have qq130 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 7 qq23 31 rfl rfl) qq72 qq16 (Tropic.Mag.rightMark _ _ _ _ qq129) :);
     have qq131 := (Tropic.Mag.plus _ _ _ _ qq130 _ (@Tropic.Mag.ofUnit qq7 qq32 _ _ (Tropic.Mag.negUnit _ _ _ qq94)) :); have qq143 := (fun (qq126 : Tropic.Promo qq7 true qq24 qq25) => have qq127 := (Tropic.Step.cmp_link _ qq18 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq126) qq93 :); have qq136 := (Tropic.Mag.weak _ _ _ qq18 _ _ (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq126) qq93 qq133 :); have qq137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq132 _ qq134) _ (Tropic.Mag.plus _ _ _ _ qq135 _ qq136) :); have qq138 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq128 _ qq131) _ qq137 :); have qq139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) qq3)) qq127 _ qq138 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq139 qq141) :) :); have qq144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl) qq143 :); have qq159 := (fun (qq149 : Tropic.Good qq7 true true qq24) => Tropic.Step.prod_nz qq7 qq19 qq23 qq24 rfl qq92 (Tropic.Step.cmp_link _ _ _ _ qq72 qq16)
     (Tropic.Step.sign_zero _ _ qq157 qq149) :); have qq161 := (fun (qq75 : ¬Tropic.Promo qq7 false qq24 qq29) => have qq145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq75 :);
     have qq146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) qq144 (Tropic.Pack.spot (Nat.pow 31 21)) qq145 :); have qq147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 17))) qq125 _ qq146 :); have qq148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq104 _ qq112) _ (Tropic.Lin.plus _ _ _ _ _ qq123 _ qq147) :); (Tropic.Lin.finish qq7 qq32 true qq24 true (Tropic.Pack.spot
     (Nat.pow 31 8)) (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
     (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 10))) (Tropic.Pack.spot (Nat.pow 31 21)))))) qq148 0 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) qq159 :) :); have qq162 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq161) :); have qq167 := (fun
     (qq74 : Tropic.Promo qq7 true qq29 (Scale.capMesh G j - qq28)) => have qq163 := (Tropic.Step.cmp_link _ qq18 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq74) (Tropic.Step.cmp_link _ qq18 _ _ qq162 qq93) :);
     have qq164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.plus qq7 qq32 _ _ qq128 _ qq130) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.strong qq7 qq32 _ _ qq8 _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ qq33 qq17 qq16) _ (@Tropic.Mag.ofUnit qq7 qq32 _ _ (Tropic.Mag.negUnit _ _ _ qq94)))) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.plus qq7 qq32 _ _ qq134 _ qq135) _
     (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq29 _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) _ _ qq53 (Tropic.Step.promo_cmp _ _ _ _ qq74) (Tropic.Step.cmp_link _ qq18 _ _ qq162 qq93) qq133) _
     (@Tropic.Mag.weak qq7 qq32 _ qq18 qq24 _ (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) qq29 _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq162 qq93 qq133))) :); have qq165 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq53 _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) qq163 _ qq164 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq165 qq141) :) :);
     have qq170 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq161) :); have qq172 := (fun (qq73 : ¬Tropic.Promo qq7 false qq29 qq31) => have qq168 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) qq73 :); have qq169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq53 qq167) (Tropic.Pack.spot
     (Nat.pow 31 26)) qq168 :); (Tropic.Lin.finish qq7 qq32 true qq29 false (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
     (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19)))))) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Lin.plus _ _ _ _ _ qq64 _ qq169) 0
     (@Tropic.checked qq7 qq32 _ 31 rfl rfl) qq170 :) :); have qq173 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq172) :); have qq174 := (Tropic.Step.cmp_link _ qq18 _ _ qq173
     (Tropic.Step.cmp_link _ qq18 _ _ qq162 qq93) :); have qq175 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.plus qq7 qq32 _ _ qq128 _ qq130) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.ofUnit qq7 qq32 _ _
     (Tropic.Mag.negUnit _ _ _ qq94)) _ qq132)) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.plus qq7 qq32 _ _ qq134 _ qq135) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq29 _
     (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq31 _ (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) qq173 (Tropic.Step.cmp_link _ qq18 _ _ qq162 qq93) qq133) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq24 _
     (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) qq29 _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq162 qq93 qq133))) :); have qq176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) qq27)) qq174 _ qq175 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ qq176 qq141) :) :); have qq180 := (@Iff.mpr _ (¬Tropic.Cmp qq7 (Scale.v g) qq8 qq23) qq179 qq178 :); have qq182 := (fun (qq71 : Tropic.Cmp qq7 (Scale.v g) qq2 qq8) => have qq181 := (@And.intro
     (Scale.Mod g qq2) (Tiny V qq4) qq71 qq180 :); (qq1 qq181 :) :); have qq185 := (fun (qq70 : Tropic.Cmp qq7 qq18 qq2 qq8) => have qq183 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq70 (Tropic.Step.cmp_z _ _ _ _ qq182) (Tropic.Mag.twoMark qq7 (Scale.v g)) :); have qq184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq182 qq16 _ qq183 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq184 :) :); have qq186 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq185 :); have qq187 := (Tropic.Lin.plus _ _ _ _ _ qq69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) qq186 :); have qq190 := (fun (qq188 : Tropic.Cmp qq7 qq18 qq2 b) =>
     have qq189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq182 qq16 _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ _ b _
     (Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) m (@Tropic.Step.cmp_link qq7 qq18 qq2 b qq188 (Tropic.Step.cmp_z _ _ _ _ qq182)) (Tropic.Mag.rootMark qq7 (Scale.v g))) _
     (@Tropic.Mag.weak qq7 qq32 _ qq18 qq2 _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) b _ (Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq188 (Tropic.Step.cmp_z _ _ _ _ qq182) (Tropic.Mag.twoMark qq7 (Scale.v g))))
     (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq189 :) :); have qq191 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq32 9 b 31 rfl rfl) qq190 :);
     have qq192 := (Tropic.Lin.ofGood _ _ _ qq2 false _ _ (Tropic.spot_intro qq7 qq32 8 qq24 31 rfl rfl) qq157 :); have qq193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) qq191 (Tropic.Pack.spot
     (Nat.pow 31 8)) qq192 :); have qq199 := (fun (qq196 : Tropic.Promo qq7 true qq2 qq25) => have qq197 := (Tropic.Step.cmp_link _ qq18 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq196) (Tropic.Step.cmp_z _ _ _ _ qq182) :);
     have qq198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl) _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) qq3)) qq197 _
     (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.strong qq7 qq32 _ _ qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq182 qq16) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq2 _
     (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq25 _ (Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq196) (Tropic.Step.cmp_z _ _ _ _ qq182) (Tropic.Mag.twoMark qq7 (Scale.v G))))
     (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq198 :) :); have qq200 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 10 qq25 31 rfl rfl) qq199 :); have qq207 := (fun
     (qq205 : Tropic.Good qq7 true true qq2) => have qq206 := (Tropic.Step.sign_zero qq7 qq2 (@Scale.capMesh_nonneg G t) qq205 :); (Tropic.Step.cmp_z _ _ _ _ qq182 qq206 :) :); have qq209 := (fun (qq66 : ¬Tropic.Promo qq7 false qq2 qq29) =>
     have qq201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq66 :); have qq202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) qq200 (Tropic.Pack.spot
     (Nat.pow 31 21)) qq201 :); have qq203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (@Tropic.Lin.ofGood qq7 qq32 _ qq2 _ _ _ (@Tropic.spot_intro qq7 qq32 17 _ 31 rfl rfl) qq124) _ qq202 :);
     have qq204 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq187 _ qq193) _ (Tropic.Lin.plus _ _ _ _ _ qq195 _ qq203) :); (Tropic.Lin.finish qq7 qq32 true qq2 true (Tropic.Pack.spot (Nat.pow 31 20))
     (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
     (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 10))) (Tropic.Pack.spot (Nat.pow 31 21)))))) qq204 0 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) qq207 :) :); have qq210 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq209) :);
     have qq211 := (Tropic.Step.cmp_link _ qq18 _ _ qq210 (Tropic.Step.cmp_z _ _ _ _ qq182) :); have qq214 := (fun (qq65 : Tropic.Promo qq7 true qq29 (Scale.capMesh G j - qq28)) => have qq212 := (Tropic.Step.cmp_link _ qq18 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq65) qq211 :); have qq213 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq53 _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) qq212 _ (@Tropic.Mag.plus qq7 qq32 _ _
     (@Tropic.Mag.strong qq7 qq32 _ _ qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq182 qq16) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq2 _
     (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq29 _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq210 (Tropic.Step.cmp_z _ _ _ _ qq182) (Tropic.Mag.twoMark qq7 (Scale.v G))) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq29 _
     (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) _ _ qq53 (Tropic.Step.promo_cmp _ _ _ _ qq65) qq211 (Tropic.Mag.twoMark qq7 (Scale.v G))))) (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq213 :) :);
     have qq217 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq209) :); have qq219 := (fun (qq52 : ¬Tropic.Promo qq7 false qq29 qq31) => have qq215 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) qq52 :); have qq216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq53 qq214) (Tropic.Pack.spot
     (Nat.pow 31 26)) qq215 :); (Tropic.Lin.finish qq7 qq32 true qq29 false (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
     (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19)))))) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Lin.plus _ _ _ _ _ qq64 _ qq216) 0
     (@Tropic.checked qq7 qq32 _ 31 rfl rfl) qq217 :) :); have qq220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq219) :); have qq221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) qq27)) (Tropic.Step.cmp_link _ qq18 _ _ qq220 qq211) _ (@Tropic.Mag.plus qq7 qq32 _ _
     (@Tropic.Mag.strong qq7 qq32 _ _ qq8 _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq182 qq16) _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq2 _
     (Tropic.spot_intro qq7 qq32 20 qq2 31 rfl rfl) qq29 _ (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq210 (Tropic.Step.cmp_z _ _ _ _ qq182) (Tropic.Mag.twoMark qq7 (Scale.v G))) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq29 _
     (Tropic.spot_intro qq7 qq32 21 qq29 31 rfl rfl) qq31 _ (Tropic.spot_intro qq7 qq32 26 qq31 31 rfl rfl) qq220 qq211 (Tropic.Mag.twoMark qq7 (Scale.v G))))) (@Tropic.checked qq7 qq32 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ qq221 :) :);
     have qq223 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq32 6 qq19 31 rfl rfl) qq222 :); have qq231 := (fun (qq42 : ¬Tropic.Promo qq7 true qq21 (Scale.v G - qq19)) => have qq225 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) qq223 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq224 qq42) :); (Tropic.Lin.finish qq7 qq32 true qq21 false (Tropic.Pack.spot
     (Nat.pow 31 3)) (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ qq50 _ qq225) 0 (@Tropic.checked qq7 qq32 _ 31 rfl rfl) qq229 :) :); have qq232 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq231) :); have qq234 := (Tropic.Mag.plus _ _ _ _ qq233 _ (@Tropic.Mag.plus qq7 qq32 _ _ (@Tropic.Mag.weak qq7 qq32 _ qq18 _ _ qq33 qq21 _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl)
     (Classical.byContradiction qq90) (Tropic.Step.cmp_z _ _ _ _ qq17) (Tropic.Mag.twoMark qq7 (Scale.v G))) _ (@Tropic.Mag.weak qq7 qq32 _ qq18 qq21 _ (Tropic.spot_intro qq7 qq32 3 qq21 31 rfl rfl) _ _ qq224 qq232 qq91
     (Tropic.Mag.twoMark qq7 (Scale.v G)))) :); have qq236 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq224 _ _ (Tropic.spot_intro qq7 qq32 1 qq8 31 rfl rfl) qq41 (Tropic.Step.cmp_link _ qq18 _ _ qq232 qq91) _ qq234 qq235 :);
     (Tropic.Mag.finish _ _ qq236 :)
   exact Classical.byContradiction qq237)

/-- Uniform boundedness in the coarsened score sense follows
even though for representatives we only require pointwise
`Fits`. At separated scales, use a soft optimization in the fine
residue charging the clip radius plus an enormous penalty for
changing the flag by appreciable normalized d₁. -/
theorem boundedPoint {I : Probe} {v : I → C.Chart g} {p : ∀ i, (v i).Point}
    (l : Legal v) (k : Legal p) :
    ∃ a, 0 ≤ a ∧ ∀ i, (v i).constant (-a) ≤ p i ∧ p i ≤ (v i).constant a := by
  obtain ⟨x,lx,m,rfl⟩ := exists_showFlag k
  rcases lt_or_ge g G with e | e
  · have lp : Legal (fun i => (v i).price (x i)) := by unfold price; exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Scale.legal_res' J_1) (Plot.app
                                                         (Scale.legal_capMesh J_1) ‹Plot x_2›)) (plot_proof fun i => Scale.capMesh_mod (x_2 i)))) (Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto (Scale.res G (Scale.v G)) J_1))
    (Plot.app (Plot.app (legal_rel J_1) (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Flag.legal_d₁ J_1) (Plot.app (legal_carrier J_1)
    (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app (lx J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
    (Plot.app (Plot.app (Plot.app (Flag.legal_clip J_1) (Plot.app (legal_carrier J_1) (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app (lx J_1) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Scale.legal_capMesh J_1) ‹Plot x_2›)) (plot_proof fun i => Scale.capMesh_mod (x_2 i))))))
    obtain ⟨f,lf,h⟩ := lp.choose_min (by exact fun I_1 => @plot_fun _ (fun i => NSA.Obj.El ↑I) (fun i x => Obj) _ _ _ (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) _ fun J r x a => Transfer.Prog.plot_readType
                                           ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J))
    have cheap i := (v i).cheap_cap e (h i) (m i)
    obtain ⟨a,b,n,w⟩ := (show Legal (fun i => G.capMesh (f i)) by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_capMesh J) (Plot.app (lf J) ‹Plot x›)).exists_mod_bound
      (fun i => (cheap i).1)
    refine ⟨g.res a,by (set_option backward.isDefEq.respectTransparency false in
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        let q5 := Scale.R.val (Scale.res g a)
                        let q6 := a - q5
                        let q7 := Tropic.Step.one q4
                        let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val g 0) q5
                        let q9 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q7) fun h => q8)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => a) fun h =>
                          Tropic.Step.zero q4)) }
                        have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 a 9 rfl rfl) (Tropic.Op.subRow q4 a q5)
                        have q11 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q9 4 a 9 rfl rfl) n
                        let q23 := Tropic.Step.two q4
                        have q25 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val g 0) q5))
                        have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q7 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx g a) b)
                        have q37 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _
                          (@Tropic.spot_intro q4 q9 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                        have q38 := Tropic.spot_intro q4 q9 5 (Tropic.Step.zero q4) 9 rfl rfl
                        have q46 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                        have q48 := fun (q1 : ¬0 ≤ Scale.res g a) => have q16 := (fun (q15 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le g _ _) q15) :); have q18 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) =>
                          have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q11 (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 9 0))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q10) _ q13 :); (Tropic.Lin.finish q4 q9 true q5 false (Tropic.Pack.spot (Nat.pow 9 3))
                          (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q14 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q16 :) :); have q19 := (Tropic.Step.promo_cmp _ _ _ _
                          (Classical.byContradiction q18) :); have q22 := (fun (q20 : Tropic.Good q4 false false q5) => have q21 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (Scale.res g a))
                          (Tropic.Step.of_zero q4 q5 false q20) :); (q1 q21 :) :); have q29 := (fun (q26 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val g 0) q5) => have q27 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _
                          (@Tropic.Op.eqZero q4 q5) q26) :); have q28 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (Scale.res g a)) q27 :); (q1 q28 :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 (Scale.res g a))
                          (Iff.mpr q25 q29) :); have q32 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v g) q7 q8) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q8) (@Iff.refl _) q30 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q4 (Scale.v g)) :);
                          have q35 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q19 q22 (Tropic.Mag.twoMark q4 (Scale.v g)) :);
                          have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q43 := (fun (q36 : ¬Tropic.Cmp q4 q23 q8 q5) =>
                          have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                          (Tropic.Lin.ofGood _ _ false q8 true _ _ q38 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q39 :); (Tropic.Lin.finish q4 q9 false q8 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q41 :) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) (Classical.byContradiction q43) q41 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q45 := (Tropic.Mag.plus _ _ _ _ q34 _
                          (Tropic.Mag.plus _ _ _ _ q35 _ q44) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) q33
                          (Tropic.Step.cmp_link _ q23 _ _ q19 q22) _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                        exact Classical.byContradiction q48),fun i => ?_⟩
    have r : ((x i).clip _ (G.capMesh_mod (f i))).box a :=
      (Flag.clip_box (G.capMesh_nonneg (f i))).mono ((le_abs_self _).trans (w i))
    dsimp only
    rw [((v i).show_eq (hy := r.fits b)).mpr (cheap i).2]
    exact (v i).show_box r b
  · obtain ⟨a,d,n,r⟩ := Flag.boxes lx
    have b : g.Mod a := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Step.one q3
                            let q6 := Tropic.Step.cost q3 (Scale.v G)
                            have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q8 := Tropic.Op.sub q3 2 (Scale.v G)
                            let q9 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v G)) (Tropic.fork q3 3 (fun h => a) (Tropic.fork q3 4 (fun h =>
                              2) fun h => q8)) }
                            have q10 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl)
                            have q11 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q10)
                            have q13 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.rscale q3 q9 _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) 1 2
                              (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (Scale.v G) 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl)
                              (@Tropic.Op.subRow q3 _ _)))
                            have q15 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 2 (Scale.v G)) (Scale.two_le G)
                            have q16 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) q15
                            have q19 := fun (q12 : ¬Tropic.Promo q3 true q4 (Scale.v G)) => have q14 := (Tropic.Lin.ofNotPromo q3 q9 q4 true (Scale.v G) (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q9 2
                              (Scale.v G) 11 rfl rfl) q12 :); have q17 := (Tropic.Lin.plus q3 q9 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q16 :);
                              (Tropic.Lin.finish q3 q9 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 1 (@Tropic.checked q3 q9 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                            have q20 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19)
                            let q21 := Tropic.Step.two q3
                            have q26 := fun (q24 : Tropic.Good q3 false false q6) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
                            have q36 := Tropic.checked q3 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                            have q38 := fun (q1 : ¬Scale.Mod g a) => have q5 := (Tropic.Step.cmp_link q3 (Scale.v G) a q4 d (Tropic.Step.cmp_z q3 (Scale.v g) a q4 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 2
                              (Scale.v G) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) e (Tropic.Step.cmp_link _ q21 _ _ q20 q5) (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q31 := (fun (q23 : Tropic.Cmp q3 q21 q6 q4) =>
                              have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) q23 q26 (Tropic.Mag.twoMark q3 (Scale.v g)) :);
                              have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q11 _ q27) (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) d (Tropic.Step.cmp_z q3 (Scale.v g) a q4 q1) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) q1 q5 _ q29 (@Tropic.checked q3 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :);
                              have q32 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (Scale.v G) 11 rfl rfl) (Tropic.Step.cost_ub _ _ q31) q26 (Tropic.Mag.twoMark q3
                              (Scale.v g)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q32) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ q33
                              (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) d (Tropic.Step.cmp_z q3
                              (Scale.v g) a q4 q1) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 3 a 11 rfl rfl) q1 q5 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                            exact Classical.byContradiction q38)
    exact ⟨g.res a,by (set_option backward.isDefEq.respectTransparency false in
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       let q5 := Scale.R.val (Scale.res g a)
                       let q6 := a - q5
                       let q7 := Tropic.Step.one q4
                       let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val g 0) q5
                       let q9 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q7) fun h => q8)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => a) fun h =>
                         Tropic.Step.zero q4)) }
                       have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 a 9 rfl rfl) (Tropic.Op.subRow q4 a q5)
                       have q11 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q9 4 a 9 rfl rfl) n
                       let q23 := Tropic.Step.two q4
                       have q25 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val g 0) q5))
                       have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q7 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx g a) b)
                       have q37 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _
                         (@Tropic.spot_intro q4 q9 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                       have q38 := Tropic.spot_intro q4 q9 5 (Tropic.Step.zero q4) 9 rfl rfl
                       have q46 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                       have q48 := fun (q1 : ¬0 ≤ Scale.res g a) => have q16 := (fun (q15 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le g _ _) q15) :); have q18 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) =>
                         have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q2 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q11 (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 9 0))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q10) _ q13 :); (Tropic.Lin.finish q4 q9 true q5 false (Tropic.Pack.spot (Nat.pow 9 3))
                         (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q14 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q16 :) :); have q19 := (Tropic.Step.promo_cmp _ _ _ _
                         (Classical.byContradiction q18) :); have q22 := (fun (q20 : Tropic.Good q4 false false q5) => have q21 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (Scale.res g a))
                         (Tropic.Step.of_zero q4 q5 false q20) :); (q1 q21 :) :); have q29 := (fun (q26 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val g 0) q5) => have q27 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _
                         (@Tropic.Op.eqZero q4 q5) q26) :); have q28 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (Scale.res g a)) q27 :); (q1 q28 :) :); have q30 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 (Scale.res g a))
                         (Iff.mpr q25 q29) :); have q32 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v g) q7 q8) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q8) (@Iff.refl _) q30 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q4 (Scale.v g)) :);
                         have q35 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) q19 q22 (Tropic.Mag.twoMark q4 (Scale.v g)) :);
                         have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q43 := (fun (q36 : ¬Tropic.Cmp q4 q23 q8 q5) =>
                         have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                         (Tropic.Lin.ofGood _ _ false q8 true _ _ q38 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q39 :); (Tropic.Lin.finish q4 q9 false q8 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q9 _ 9 rfl rfl) q41 :) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q4 q9 2 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q5 9 rfl rfl) (Classical.byContradiction q43) q41 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q45 := (Tropic.Mag.plus _ _ _ _ q34 _
                         (Tropic.Mag.plus _ _ _ _ q35 _ q44) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q7 9 rfl rfl) q33
                         (Tropic.Step.cmp_link _ q23 _ _ q19 q22) _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                       exact Classical.byContradiction q48),fun i => (v i).show_box (r i) b⟩

end OAI.NumberTheory.RankCircuits.HX.Chart
