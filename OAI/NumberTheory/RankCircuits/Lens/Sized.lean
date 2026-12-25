-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Cell
public import OAI.NumberTheory.RankCircuits.Lens.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace RadialView

variable {X Y : C.Obj}

/-- Exact length law, allowing products (finite multiplicity).
Used with s moderate. -/
structure Sized (P : RadialView X) (s : Slot) (k : G.R := 1)
    : Prop extends On P s.a s.b where
  k0 : 0 ≤ k
  klim : k.val ≼ 1
  rank {l r : ℝˢ} (c : s.Cell l r) :
    (P.slice l r).rank = k * G.res (s.muOn l r)

theorem slice_prod (P : RadialView X) (Q : RadialView Y) (l r : ℝˢ) :
    (P.prod Q).slice l r = (P.slice l r).prod (Q.slice l r) := by
  ext <;> simp [slice,prod]

namespace Sized

variable {s : Slot} {P : RadialView X} {Q : RadialView Y} {k j : G.R}

theorem prod (p : P.Sized s k) (q : Q.Sized s j) :
    (P.prod Q).Sized s (k+j) := by
  refine ⟨p.toOn.prod q.toOn, add_nonneg p.k0 q.k0, by (set_option backward.isDefEq.respectTransparency false in
                                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                        let qq5 := Tropic.Step.two qq4
                                                        let qq6 := Scale.R.val k + Scale.R.val j
                                                        let qq7 := Tropic.Step.one qq4
                                                        have qq10 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq4 2 (fun h => Scale.R.val j) fun h =>
                                                          Scale.R.val k) }) 3 (Scale.R.val k) 7 rfl rfl
                                                        have qq11 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq4 2 (fun h => Scale.R.val j) fun h =>
                                                          Scale.R.val k) }) 2 (Scale.R.val j) 7 rfl rfl
                                                        have qq12 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq4 2 (fun h => Scale.R.val j) fun h =>
                                                          Scale.R.val k) }) 1 qq6 7 rfl rfl
                                                        have qq13 := Tropic.Lin.radd _ _ _ _ qq10 _ _ qq11 _ _ qq12 (@Eq.refl (Hy ℝ) qq6)
                                                        have qq14 := Tropic.Lin.ofZero _ _ false qq6 _ (Tropic.Lin.rzNeg _ _ _ qq13)
                                                        have qq24 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq4 2 (fun h => Scale.R.val j) fun h =>
                                                          Scale.R.val k) }) 0 qq7 7 rfl rfl
                                                        have qq27 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq4 2 (fun h => Scale.R.val j) fun h =>
                                                          Scale.R.val k) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 7 1)))))) 7 rfl rfl
                                                        have qq29 := fun (qq1 : ¬Grow 2 (Scale.R.val (k + j)) 1) => have qq8 := (Tropic.Step.cmp_link qq4 (Scale.v G) qq6 qq7 (@Scale.R.mod G (k + j))
                                                          (Tropic.Step.cmp_z qq4 qq5 qq6 qq7 qq1) :); have qq17 := (fun (qq15 : Tropic.Cmp qq4 qq5 qq6 (Scale.R.val k)) => have qq16 := (Tropic.Mag.forceOut _ _ _ qq5 _ _
                                                          (@Tropic.spot_intro qq4 _ 0 qq7 7 rfl rfl) _ _ qq12 qq1 qq8 _ (@Tropic.Mag.plus qq4 _ qq5 _ (@Tropic.Mag.weak qq4 _ qq5 qq5 _ _ qq10 qq7 _ (@Tropic.spot_intro qq4 _ 0 qq7 7 rfl rfl)
                                                          (@klim G kx C X P s k p) (@Tropic.Step.cmp_link qq4 qq5 qq6 _ qq15 (Tropic.Step.cmp_z qq4 qq5 qq6 qq7 qq1)) (@Tropic.Mag.rootMark qq4 qq5)) _
                                                          (@Tropic.Mag.weak qq4 _ qq5 qq5 qq6 _ qq12 _ _ qq10 qq15 (Tropic.Step.cmp_z qq4 qq5 qq6 qq7 qq1) (@Tropic.Mag.rootMark qq4 qq5))) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                          (Tropic.Mag.finish _ _ qq16 :) :); have qq18 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq10 qq17 :); have qq22 := (fun (qq9 : ¬Tropic.Cmp qq4 qq5 qq6 (Scale.R.val j)) =>
                                                          have qq19 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq11 qq9 :); have qq20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) qq18 (Tropic.Pack.spot
                                                          (Nat.pow 7 2)) qq19 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro qq4 _ 1 qq6 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq14 _ qq20) 0 (@Tropic.checked qq4 _ _ 7 rfl rfl)
                                                          (Tropic.Step.cmp_z qq4 qq5 qq6 qq7 qq1) :) :); have qq23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq22) (Tropic.Step.cmp_z qq4 qq5 qq6 qq7 qq1) :);
                                                          have qq25 := (Tropic.Mag.weak _ _ _ qq5 _ _ qq11 _ _ qq24 (klim q) qq23 (Tropic.Mag.rootMark qq4 qq5) :); have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _
                                                          (@Tropic.Mag.weak qq4 _ qq5 qq5 qq6 _ qq12 _ _ qq11 (Classical.byContradiction qq22) (Tropic.Step.cmp_z qq4 qq5 qq6 qq7 qq1) (Tropic.Mag.rootMark qq4 qq5)) :);
                                                          have qq28 := (Tropic.Mag.forceOut _ _ _ qq5 _ _ qq24 _ _ qq12 qq1 qq8 _ qq26 qq27 :); (Tropic.Mag.finish _ _ qq28 :)
                                                        exact Classical.byContradiction qq29), ?_⟩
  intro l r c
  rw [slice_prod,add_mul,← p.rank c,← q.rank c]
  unfold Hom.rank
  rw [← Obj.Sub.dim_prod]
  congr 1
  apply Obj.Sub.ext; rw [Obj.El.forall_pair]
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,Obj.El.exists_pair]

theorem dim (p : P.Sized s k) : X.dim = k * G.res s.mu := by
  have := p.rank s.full
  rw [p.slice_all,s.muOn_full,Hom.rank,
    show (Hom.id X).range = ⊤ by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]] at this
  exact this

theorem dim_slice_le (p : P.Sized s k) (U : X.Sub)
    {l r : ℝˢ} (c : s.Cell l r) :
    ((P.slice l r).image U).dim ≤ k * G.res (s.muOn l r) := by
  rw [← p.rank c]
  exact Obj.Sub.dim_mono (Hom.image_le_range ..)

theorem dim_mod {g : Scale} (p : P.Sized s k) (hs : s.Mod g)
    (U : X.Sub) : g.Mod U.dim.val := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (Obj.Sub.dim U)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q8 := Tropic.Step.zero q5
   have q9 := Tropic.Step.inv_good q5 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true true
   have q10 := Tropic.Step.inv_good q5 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl false false
   have q13 := fun (q7 : Tropic.Good q5 false false (HB.a (Slot.I s))) => have q11 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q10 q7) :);
     (@Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q5 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q5 q8 (HB.a (Slot.I s))) (HB.a_pos (Slot.I s)) (Iff.mp q9 q11) :)
   have q14 := Tropic.Step.cmp_link q5 (Scale.v g) (HB.a (Slot.I s)) q6 (@And.left _ _ hs) q13
   let q16 := HB.ell (Slot.I s)
   let q17 := Scale.R.val (Scale.res G (Slot.mu s))
   let q18 := Scale.R.val k * q17
   let q19 := Tropic.Step.cost q5 (Scale.v G)
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.mu s - q17) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => Scale.R.val k)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => q17) fun h => q18) (Tropic.fork q5 6 (fun h => Slot.t s * Slot.ell s) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v G) fun h =>
     Slot.t s) (Tropic.fork q5 10 (fun h => q16) fun h => 2)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 2 (Scale.v G)) fun h => Tropic.Op.sub q5 q6 q16) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 (Scale.R.val
     (Obj.dim X)) q18) (Tropic.fork q5 15 (fun h => Scale.R.val (Obj.dim X)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (Obj.dim X)))))) }
   have q22 := Tropic.spot_intro q5 q21 13 (Tropic.Op.sub q5 q6 q16) 21 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (Tropic.Op.subRow q5 q6 q16)
   have q24 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) 2
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 12 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 11 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 11 _ 21 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 1 q6 21 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ q25
   have q27 := Tropic.spot_intro q5 q21 8 (Scale.v G) 21 rfl rfl
   have q29 := Tropic.spot_intro q5 q21 12 (Tropic.Op.sub q5 2 (Scale.v G)) 21 rfl rfl
   have q30 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v G))) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
   have q33 := fun (q31 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q16)) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q5 q16 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q16) (@Tropic.Step.sign_cover q5 _ q31))
   have q34 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q22 (Classical.byContradiction q33)
   have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 13)) q34 2
   have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q29 q30) _ q35
   have q38 := fun (q15 : ¬Tropic.Promo q5 true q16 (Scale.v G)) => have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q15) :); (Tropic.Lin.finish q5 q21 true q16 true (Tropic.Pack.spot (Nat.pow 21 10)) (@Tropic.spot_intro q5 _ 10 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.times
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) 2)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 13)) 2)))
                                                        (Tropic.Lin.plus _ _ _ _ _ q28 _ q36) 1 (@Tropic.checked q5 q21 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q8 q16) (@HB.ell_pos _)) :)
   have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
   have q42 := fun (q40 : Tropic.Good q5 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q8 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q16 true q40)
   let q43 := Tropic.Step.two q5
   let q44 := Tropic.Mag.join q5 (Scale.v G) (Scale.v g)
   have q45 := Tropic.Mag.weak _ _ _ q43 _ _ q27 _ _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_link _ q43 _ _ q39 q42) (Tropic.Mag.twoMark q5 q44)
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 21 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q45
   have q49 := fun (q47 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q8 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q47)
   have q50 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q44)
   have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 (Slot.t s) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (And.right (@And.right _ _ hs)) q49 q50
   have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl)
   have q55 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q54)
   have q58 := fun (q56 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q56)
   have q68 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) 1))) 21 rfl rfl
   have q69 := @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q8 q16) (HB.ell_pos (Slot.I s))
   have q71 := fun (q64 : ¬Tropic.Cmp q5 q43 q16 q6) => have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 1))) q65 (Tropic.Pack.spot (Nat.pow 21 13)) q34 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q16 _ (Tropic.Lin.rzNeg _ _ _ q23)) _ q66 :);
     (Tropic.Lin.finish q5 q21 true q16 true (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13))
        (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.spot (Nat.pow 21 13)))) q67 0 q68 q69 :)
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (Classical.byContradiction q71) q42 (Tropic.Mag.rootMark q5 q43)
   have q89 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 0 _ 21 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 4 q17 21 rfl rfl) _ _
     (@Tropic.spot_intro q5 q21 6 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q17)))
   have q90 := Tropic.spot_intro q5 q21 6 (Slot.t s * Slot.ell s) 21 rfl rfl
   have q92 := Tropic.spot_intro q5 q21 3 (Scale.R.val k) 21 rfl rfl
   have q94 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 14 _ 21 rfl rfl) q18 _ (Tropic.spot_intro q5 q21 5 q18 21 rfl rfl) _ _
     (@Tropic.spot_intro q5 q21 15 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q18)) _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 16 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 15 _ 21 rfl rfl) q2 _
     (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
   have q97 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q18) (@Iff.mp _ _ (@RTrop.eq G _ _) (@dim G kx C X s P k p)))
   have q98 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q5 q21 14 _ 21 rfl rfl) q97
   have q99 := Tropic.spot_intro q5 q21 16 (Tropic.Op.sub q5 q2 (Scale.R.val (Obj.dim X))) 21 rfl rfl
   have q100 := Iff.mp (@RTrop.le G (Obj.Sub.dim U) (Obj.dim X)) (@Obj.Sub.dim_le G kx C X U)
   have q101 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Scale.R.val (Obj.dim X)))) (Tropic.Op.leSub q5 q2 (Scale.R.val (Obj.dim X))) q100
   have q102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q99 q101)
   have q104 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (Obj.Sub.dim U)) (@Obj.Sub.dim_nonneg G kx C X U)
   have q112 := Tropic.Mag.times _ _ _ _ q55 2
   have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 (Slot.t s) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (And.right (@And.right _ _ hs)) q49 (Tropic.Mag.rootMark q5 (Scale.v g))
   have q128 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (Classical.byContradiction q71) q42 (Tropic.Mag.twoMark q5 (Scale.v g))
   have q132 := Tropic.spot_intro q5 q21 0 (Slot.mu s - q17) 21 rfl rfl
   have q142 := fun (q1 : ¬Scale.Mod g q2) => have q63 := (fun (q53 : Tropic.Cmp q5 q43 q19 q6) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) q53 q58
     (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q55 _ q59) (@Tropic.checked q5 q21 _ 21 rfl rfl) :);
     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (@Scale.R.mod G (Obj.Sub.dim U)) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) q60 :);
     have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) q1 q14 _ q61 (@Tropic.checked q5 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :);
     have q79 := (fun (q52 : Tropic.Cmp q5 q43 (Scale.v G) q16) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) q52 (Tropic.Step.cmp_link _ q43 _ _ q39 q42) (Tropic.Mag.rootMark q5 q43) :);
     have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 q43 _ (@Tropic.Mag.ofUnit q5 q21 q43 _ (Tropic.Mag.negUnit _ _ _ q54)) _ (@Tropic.Mag.weak q5 q21 q43 q43 q19 _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) _ _ q27
     (@Tropic.Step.cost_ub q5 _ q63) q58 (@Tropic.Mag.rootMark q5 q43))) _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) _ q74
     (@Tropic.checked q5 q21 _ 21 rfl rfl) :); have q76 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q54) _ q76 :);
     have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q19 21 rfl rfl) q63 q14 _ q77 (@Tropic.checked q5 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :);
     have q80 := (Tropic.Mag.strong _ _ q44 _ _ _ (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) _ _ q27 q79 q42 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 q44 _ (@Tropic.Mag.ofMul q5 q21 _ _
     (Tropic.spot_intro q5 q21 9 (Slot.t s) 21 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 6 _ 21 rfl rfl) rfl (@Tropic.Step.prod_nz q5 _ q16 _ rfl q49 q42))) _ q80 :);
     have q82 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q51 _ q81) :); have q85 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) (Slot.t s * Slot.ell s) q6) => have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 1 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 21 rfl rfl) q3 q14 _ q82 (@Tropic.checked q5 q21 _ 21 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ q83 (@Tropic.Mag.forceOut q5 q21 q44 _ q6 _
     (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) q1 q14 _ (@Tropic.Mag.weak q5 q21 q44 _ q2 _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl)
     (@Scale.R.mod G (Obj.Sub.dim U)) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (@Tropic.Mag.leftMark q5 q44 _ _ (Tropic.Mag.rootMark q5 q44))) (@Tropic.checked q5 q21 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q84 :) :);
     have q86 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Slot.mu s)) (Classical.byContradiction q85) :); have q87 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (Slot.mu s - q17)) (@Iff.refl _) q86 :); have q106 := (fun
     (q103 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1 (Tropic.Step.sign_zero _ _ q104 q103) :); have q108 := (fun (q93 : ¬Tropic.Promo q5 true q2 q18) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q21 5 q18 21 rfl rfl) q93 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q95 :); (Tropic.Lin.finish q5 q21 true q2 true (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q102) 0
     (@Tropic.checked q5 q21 _ 21 rfl rfl) q106 :) :); have q109 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108) :); have q110 := (Tropic.Step.cmp_link _ q43 _ _ q109 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :);
     have q111 := (Tropic.Mag.ofMul _ _ _ _ q92 _ _ (Tropic.spot_intro q5 q21 4 q17 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q18 21 rfl rfl) rfl q110 :); have q113 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q111 :); have q117 := (fun
     (q114 : Tropic.Good q5 false false (Scale.R.val k)) => have q115 := (Tropic.Step.prod_left q5 (Scale.R.val k) q17 q18 rfl q114 :); (Tropic.Step.cmp_link _ q43 _ _ q109 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) q115 :) :);
     have q118 := (Tropic.Mag.weak _ _ _ q43 _ _ q92 _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (klim p) q117 (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) _
     (Tropic.Mag.plus _ _ _ _ q118 _ q119) :); have q121 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q18 21 rfl rfl) q109 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1)
     (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofMul q5 q21 _ _ (Tropic.spot_intro q5 q21 9 (Slot.t s) 21 rfl rfl) q16 _
     (Tropic.spot_intro q5 q21 10 q16 21 rfl rfl) _ _ q90 rfl (@Tropic.Step.prod_nz q5 _ q16 _ rfl q49 q42))) _ q121 :); have q126 := (fun (q123 : Tropic.Good q5 false false q17) => have q124 := (Tropic.Step.prod_right q5
     (Scale.R.val k) q17 q18 rfl q123 :); (Tropic.Step.cmp_link _ q43 _ _ q109 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) q124 :) :); have q131 := (fun (q91 : Tropic.Cmp q5 q43 q17 (Slot.t s * Slot.ell s)) =>
     have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q17 21 rfl rfl) _ _ q90 q91 q126 (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q129 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q127 _ q128) :);
     have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q120 _ q129) (@Tropic.checked q5 q21 _ 21 rfl rfl) :);
     (Tropic.Mag.finish _ _ q130 :) :); have q136 := (fun (q88 : ¬Tropic.Cmp q5 q43 q17 (Slot.mu s - q17)) => have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q132 q88 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q90 q131) (Tropic.Pack.spot (Nat.pow 21 0)) q133 :); (Tropic.Lin.finish q5 q21 false q17 true (Tropic.Pack.spot (Nat.pow 21 4))
     (Tropic.spot_intro q5 q21 4 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q134) 0 (@Tropic.checked q5 q21 _ 21 rfl rfl) q126 :) :);
     have q137 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q126 :); have q138 := (Tropic.Mag.weak _ _ _ q43 _ _ q92 _ _ (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) (klim p) q117 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
     have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q43 q2 _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) q18 _ (Tropic.spot_intro q5 q21 5 q18 21 rfl rfl) q109 (Tropic.Step.cmp_z q5
     (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q21 _ q43 q17 _ (Tropic.spot_intro q5 q21 4 q17 21 rfl rfl) _ _ q132 (Classical.byContradiction q136) q126 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
     have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (Tropic.Mag.negUnit _ _ _ q54)) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.strong q5 q21 _ _ q6 _
     (Tropic.spot_intro q5 q21 1 q6 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 2 q2 21 rfl rfl) q1 q14) _ (@Tropic.Mag.ofUnit q5 q21 _ _ q111))) _ q139 :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q87 q137 _ q140 (@Tropic.checked q5 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :)
   exact Classical.byContradiction q142)

end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
