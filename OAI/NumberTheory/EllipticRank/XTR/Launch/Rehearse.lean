-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Track
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Keys
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Pack
public import OAI.NumberTheory.EllipticRank.XTR.Play.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Dither
variable {I R : NSA.Obj.{0}} [HFinite I] [HFinite R]

/-- Act on packets at every replica throughout the tape. -/
def perform (k : Seats I) (p : HPerm (Packet I)) :
    HPerm (Samples (Tape Dot R)) :=
  Stock.repeatOn (align (echo (place k) p))

namespace Stock

variable [Testable (Tape Dot R)] {V : C.Obj} {pos : 0 < V.dim}
    (z : Stock (Tape Dot R) pos)
    {source : Menu I} {menu : Menu Dot} {d : Deck z.tray.lab}
    (base : d.base = z.call) (key : Keyed (rich G) menu z.pool)

include key

omit [Deep G] in
theorem X_spin (p : HPerm Pairing) (r : Reads) :
    (z.X (himage p r)).pull (align (sew (raise pointPatch p))) ≈ᵣ[rich G] z.X r := by
  have t := key.perm (ink r) (raise pointPatch p)
  rw [point_image] at t; exact t

theorem d_spin (base : d.base = z.call) (p : HPerm Pairing) (u b) :
    z.tray.Follows (peak G) (repeatOn (align (sew (raise pointPatch p))))
      (d.x (p u) b) (d.x u b) := by
  simp only [Deck.x,base, call]
  apply follows
  · simpa only [image_full] using z.X_spin key p full
  rcases signs b with rfl|rfl
  · simpa only [readSign_plus,image_one] using z.X_spin key p {u}
  · simpa only [readSign_minus,image_compl,image_one] using z.X_spin key p (oppSet {u})

variable (script : Scripts source menu tracks)
    (small : accuracy.Mod (hcard I)) (k : Seats I)
include script small

omit [HFinite I] in
theorem invariant (p) (req : p ∈ source) (l) (ok : Preserves p l) (r) (hit : Matches k r l) :
    (z.X r).pull (align (echo (place k) p)) ≈ᵣ[rich G] z.X r :=
  key.echo_key script (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 _ _
                           let q2 := Scale.v locTier
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           let q8 := Q 509999900
                           have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.of_zero q5 q8 true q7)
                           have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                           have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                           have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q12)
                           let q14 := Scale.R.val (Scale.res G q2)
                           let q15 := q2 - q14
                           let q16 := Tropic.Step.cost q5 q2
                           have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q18 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                                              Q 510000000))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => hnatCast (Lookup.hlength tracks (hcard I))) fun h => q14) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q14)
                             (Tropic.fork q5 8 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
                           have q19 := Tropic.spot_intro q5 q18 4 (Q 510000000) 11 rfl rfl
                           have q20 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                           have q21 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q20)
                           have q22 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                           have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) _ _ q19 q13 q11 _ q21 q22
                           let q25 := Tropic.Step.two q5
                           have q26 := Tropic.spot_intro q5 q18 5 (hnatCast (Lookup.hlength tracks (hcard I))) 11 rfl rfl
                           have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl)
                           have q29 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q28)
                           have q32 := fun (q30 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q30)
                           have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                           have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 7 _ 11 rfl rfl) (Tropic.Mag.rootMark q5 q14)
                           have q65 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 8 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) 1 2
                             (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 9 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 11 rfl rfl)
                             (@Tropic.Op.subRow q5 _ q2)))
                           have q67 := Tropic.spot_intro q5 q18 9 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                           have q68 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509999900))
                           have q71 := fun (q64 : ¬Tropic.Promo q5 true q6 q2) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) q64 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 3))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q67 q68) :);
                             (Tropic.Lin.finish q5 q18 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))
                                (Tropic.Lin.plus _ _ _ _ _ q65 _ q69) 1 (@Tropic.checked q5 q18 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                           have q72 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q71)
                           have q77 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q28)
                           have q78 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl)
                           have q80 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                           have q82 := fun (q1 : ¬Grow (Scale.R.val (rich G)) (hnatCast (Lookup.hlength tracks (hcard I))) 1) => have q27 := (Tropic.Step.cmp_z q5 q14 (hnatCast (Lookup.hlength tracks (hcard I))) q6 q1 :); have q37 := (fun
                             (q24 : Tropic.Cmp q5 q25 q16 q6) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) q24 q32 (Tropic.Mag.twoMark q5 q14) :);
                             have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
                             have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (cost small) q27 q34 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) _ _ q26 q1 q11 _ q35 (@Tropic.checked q5 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q39 := (Tropic.Mag.weak _ _ _ q25 _ _
                             (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q32 q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.weak q5 q18 _ q8 q2 _
                             (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q25 q16 q2 (Tropic.Step.cost_ub _ _ q37) q32)
                             (@Tropic.Mag.leftMark q5 _ q8 _ q20)) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.negUnit q5 q18 _ (@Tropic.Mag.ofOne q5 q18 _
                             (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl)))) _ q40 :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) _ q41 (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
                             have q43 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q5 q18 _ q25 q2 _
                             (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) (@Tropic.Step.cost_lb q5 q2) (@Tropic.Step.cmp_link q5 q25 q16 q2 (Tropic.Step.cost_ub _ _ q37) q32) q38) :);
                             have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl))) _ q44 :); have q48 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                             have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) q3 q11 _ q45 (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q46) :) :); have q49 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q48) :); have q50 := (@Iff.mp _ (¬Tropic.Cmp q5
                             (Scale.v G) q6 q15) (@Iff.refl _) q49 :); have q59 := (fun (q52 : Tropic.Promo q5 true q2 q14) => have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q5 q18 q14 q25 q14 _
                             (Tropic.spot_intro q5 q18 6 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 q14) (@Tropic.Step.cmp_link q5 q25 q2 q14 (@Tropic.Step.promo_cmp q5 q2 q14 _ q52)
                             (@Tropic.Step.cmp_link q5 q25 q16 q2 (Tropic.Step.cost_ub _ _ q37) q32)) (Tropic.Mag.twoMark q5 q14)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q5 q18 q14 _
                             (@Tropic.Mag.weak q5 q18 q14 q25 q16 _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q32 (Tropic.Mag.twoMark q5 q14)) _
                             (@Tropic.Mag.weak q5 q18 q14 q25 q2 _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) q14 _ (Tropic.spot_intro q5 q18 6 q14 11 rfl rfl) (@Tropic.Step.promo_cmp q5 q2 q14 _ q52) (@Tropic.Step.cmp_link q5 q25 q16 q2
                             (Tropic.Step.cost_ub _ _ q37) q32) (Tropic.Mag.twoMark q5 q14))) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) _ q55 (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
                             have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (cost small) q27 q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) _ _ q26 q1 q11 _ q57 (@Tropic.checked q5 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                             (Tropic.spot_intro q5 q18 6 q14 11 rfl rfl) q59 :); have q74 := (fun (q51 : ¬Tropic.Promo q5 true q2 q15) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q15 11 rfl rfl) q51 :);
                             have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 q18 _ q2 _ (@Tropic.Lin.radd q5 q18 q15 _ (@Tropic.spot_intro q5 q18 0 q15 11 rfl rfl) q14 _ (@Tropic.spot_intro q5 q18 6 q14 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl)
                             (@Tropic.Op.subRow q5 q2 q14))) _ q62 :); (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 0))))) q63 0 (@Tropic.checked q5 q18 _ 11 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :);
                             have q76 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.cost_ub _ _ q37) q32 :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _ (@Tropic.Mag.plus q5 q18 _ _
                             (@Tropic.Mag.weak q5 q18 _ q25 q16 _ (Tropic.spot_intro q5 q18 2 q16 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q32 (@Tropic.Mag.twoMark q5 _)) _
                             (@Tropic.Mag.weak q5 q18 _ q25 q2 _ (Tropic.spot_intro q5 q18 3 q2 11 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 0 q15 11 rfl rfl) q75 q76 (@Tropic.Mag.twoMark q5 _))) :);
                             have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) q50 (Tropic.Step.cmp_link _ q25 _ _ q75 q76) _ q79 q80 :);
                             (Tropic.Mag.finish _ _ q81 :)
                           exact Classical.byContradiction q82)) req _ _ _
    (fun j i => by rw [place_slot,mem_ink]; exact hit j i) ok (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := tracks + 1
                                                                   let q3 := tracks * q2 + hcard I
                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                   let q6 := Tropic.Step.zero q5
                                                                   let q7 := Q 504000000
                                                                   have q8 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                   have q9 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q8 rfl
                                                                   let q10 := Tropic.Step.one q5
                                                                   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q12 := Tropic.X.NF.scale q5 q10 2 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q9
                                                                   have q15 := fun (q13 : ¬Tropic.Good q5 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.sign_cover _ _ q13)
                                                                   have q16 := Tropic.X.D.good _ _ q10 _ _ _ q12 (Classical.byContradiction q15)
                                                                   have q17 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                                   have q18 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q16 q17) (Tropic.X.NF.one q5)
                                                                   have q19 := Tropic.X.D.good _ _ q7 _ q10 _ (Tropic.X.NF.one q5) q18
                                                                   let q21 := Tropic.Step.two q5
                                                                   let q22 : (Hy ℝ) := hnatCast tracks + hnatCast 1
                                                                   let q24 := Q 503000000
                                                                   have q26 := fun (q23 : Tropic.Good q5 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q5 true true q24) (Tropic.Op.ltNot q5 q6 q24) (@And.left _ _ (@Q_large _))
                                                                     (Tropic.Step.of_zero q5 q24 true q23)
                                                                   have q27 := Tropic.Step.cmp_link q5 (Scale.v (QS 503000000)) q24 q10 (@And.right _ _ (@QS_cmp _)) q26
                                                                   let q28 := Q 505000000
                                                                   let q29 : (Hy ℝ) := hnatCast (QN 504000000)
                                                                   let q30 : (Hy ℝ) := hnatCast q2
                                                                   let q31 := hnatCast tracks * q30
                                                                   let q32 := Tropic.Step.cost q5 (Scale.v (QS 503000000))
                                                                   let q33 : (Hy ℝ) := hnatCast (hcard I)
                                                                   have q34 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                         Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                         (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 2 (Tropic.Step.cost q5 q24) 21 rfl rfl
                                                                   have q35 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q21 q24)
                                                                   have q36 := Tropic.Mag.marked _ _ _ _ _ q34 (Tropic.Mag.rightMark _ _ _ _ q35)
                                                                   have q37 := Tropic.Mag.weak _ _ _ q21 _ _ (@Tropic.spot_intro q5 _ 1 q24 21 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q5 q24) q26 (@Tropic.Mag.leftMark q5 _ q21 q24 q35)
                                                                   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 21 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q36 _ q37)
                                                                   have q39 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                         Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                         (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 0 q10 21 rfl rfl
                                                                   have q40 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                         Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                         (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 1 q24 21 rfl rfl
                                                                   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q21 q24 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                   have q42 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                      Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                      (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
                                                                   have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q40 q41 q27 _ q38 q42
                                                                   have q44 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 504000000 rfl
                                                                   have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q24 q7 q10) (@Iff.refl _) (Q_gap q44)
                                                                   have q46 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                         Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                         (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 3 q7 21 rfl rfl
                                                                   have q47 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                         Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                         (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 4 q22 21 rfl rfl
                                                                   have q51 := Tropic.Op.aliasEq q5 q30 q22 (Cash.NSARules.nat_add tracks 1)
                                                                   let q52 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1)
                                                                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   let q53 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) q52
                                                                   have q54 := Tropic.Op.aliasEq q5 (hnatCast 1) q10 Cash.NSARules.nat_one
                                                                   have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                                   have q56 := Tropic.X.NF.scale q5 q10 (hnatCast 1) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5))) 0 1 0 0 rfl q54 (Tropic.X.NF.one q5) q55
                                                                   have q57 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q52 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   have q58 := Tropic.X.NF.add q5 q29 (hnatCast 1) q22 q52 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5))) q53 rfl (Tropic.X.NF.atom q5 q29) q56 q57
                                                                   have q59 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) q52
                                                                   have q60 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 (@Eq.refl Bool true)
                                                                   have q62 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q55 q61 q59
                                                                   have q63 := Tropic.X.NF.scale q5 q22 q30 q53 q53 0 1 0 0 (@Eq.refl Bool true) q51 q58 q62
                                                                   let q64 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 2)
                                                                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   let q65 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q64 q52
                                                                   have q66 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q52 q64
                                                                   have q67 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
                                                                   have q69 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q29 _ _ _ 1 1 q8
                                                                   have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                   have q71 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q68 q70 q66
                                                                   have q72 := Tropic.X.NF.mul q5 q29 q30 q31 q52 q53 q65 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q31) (Tropic.X.NF.atom q5 q29) q63 q71
                                                                   have q74 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                   have q75 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 2) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q76 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q77 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q76 q74
                                                                   have q79 := Tropic.Mag.marked _ _ _ _ _ q34 (@Tropic.Mag.rightMark q5 _ q21 q24 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.rootMark q5 _)))
                                                                   have q80 := Tropic.Mag.weak _ _ _ q21 _ _ q40 _ _ q34 (Tropic.Step.cost_lb q5 q24) q26 (@Tropic.Mag.leftMark q5 _ q21 q24 (@Tropic.Mag.leftMark q5 _ _ q7
                                                                     (@Tropic.Mag.rootMark q5 _)))
                                                                   have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q39)) _ (Tropic.Mag.plus _ _ _ _ q79 _ q80)
                                                                   have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q40 q41 q27 _ q81 q42
                                                                   have q83 := Tropic.Mag.weak _ _ _ q21 _ _ q46 _ _ (@Tropic.spot_intro q5 _ 5 _ 21 rfl rfl) (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q45)
                                                                     (@Tropic.Mag.leftMark q5 _ q21 q24 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.rootMark q5 _)))
                                                                   have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q7 _ (@Tropic.spot_intro q5 _ 5 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q7
                                                                     (@Tropic.Mag.rootMark q5 _))) _ q83
                                                                   have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q39)) _ q84
                                                                   have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q46 q45 q27 _ q85 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true))
                                                                   have q87 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 505000000 rfl
                                                                   have q88 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q28 q10) (@Iff.refl _) (Q_gap q87)
                                                                   have q93 := fun (q91 : Tropic.Good q5 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
                                                                   have q99 := fun (q90 : Tropic.Cmp q5 q21 q32 q10) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q32 21 rfl rfl) _ _ q39 q90 q93
                                                                     (Tropic.Mag.rootMark q5 q21) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q21 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q39))) _ q94 :);
                                                                     have q96 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q32 21 rfl rfl) _ q95 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :);
                                                                     have q97 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q39 (@And.right _ _ (@QS_cmp _)) q26 q96 :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q40 q41 q27 _ q97
                                                                     (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q98 :)
                                                                   have q100 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                          Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                          (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10
                                                                     (Tropic.fork q5 9 (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 10 q32 21 rfl rfl
                                                                   have q101 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                          Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                          (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10
                                                                     (Tropic.fork q5 9 (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 11 (Scale.v (QS 503000000)) 21 rfl rfl
                                                                   have q102 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q21 q24) q7)
                                                                   have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q102)
                                                                   have q104 := Tropic.Mag.weak _ _ _ q21 _ _ q100 _ _ q101 (Tropic.Step.cost_ub _ _ q99) q93 q103
                                                                   have q105 := Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.weak q5 _ _ q24 _ _ q101 q10 _ q39 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q21 q32 _
                                                                     (Tropic.Step.cost_ub _ _ q99) q93) (@Tropic.Mag.rightMark q5 _ q21 q24 (Tropic.Mag.leftMark _ _ _ _ q102)))
                                                                   have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q39))) _ q105
                                                                   have q107 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q32 21 rfl rfl) _ q106 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true))
                                                                   have q110 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                          Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                          (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10
                                                                     (Tropic.fork q5 9 (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 6 q28 21 rfl rfl
                                                                   have q111 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                       Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                       (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) 21 rfl rfl
                                                                   have q114 := fun (q78 : Tropic.Cmp q5 q21 q28 q33) => have q89 := (Tropic.Step.cmp_link _ _ _ _ q78 (Tropic.Step.cmp_z _ _ _ _ q88) :);
                                                                     have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 12 q33 21 rfl rfl) _ _ q39 small q89 q107 :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _
                                                                     (@Tropic.Mag.weak q5 _ _ q21 q28 _ (@Tropic.spot_intro q5 _ 6 q28 21 rfl rfl) q33 _ (@Tropic.spot_intro q5 _ 12 q33 21 rfl rfl) q78
                                                                     (Tropic.Step.cmp_z _ _ _ _ q88) q103) :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q110 q88 q27 _ q109 q111 :); have q113 := (Tropic.Mag.joinOut _ _ _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q82 q86) q112 :); (Tropic.Mag.finish _ _ q113 :)
                                                                   let q115 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 (nat_lit 1)
                                                                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   have q116 := Tropic.X.D.small q5 true q28 true q33 q115 (Tropic.X.NF.atom q5 q33) q114
                                                                   have q117 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q118 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5))))
                                                                   have q119 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El
                                                                     (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29
                                                                     (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q120 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q118 q119
                                                                   have q122 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q64 q52
                                                                   have q123 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 2) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 (@Eq.refl Bool true)
                                                                   have q125 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q124 q61 q122
                                                                   let q126 : (Hy ℝ) := hnatCast (tracks * q2)
                                                                   have q127 := Tropic.X.NF.scale q5 q31 q126 q65 q65 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ q31 (@Cash.NSARules.nat_mul _ q2)) q72 q125
                                                                   let q128 := q126 + q33
                                                                   let q129 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q115 q64) q52
                                                                   have q130 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q64 q115
                                                                   have q131 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q115 q64) q52
                                                                   have q132 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q130 q131
                                                                   have q133 := Tropic.X.NF.add q5 q126 q33 q128 q65 q115 q129 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q128) q127 (Tropic.X.NF.atom q5 q33) q132
                                                                   have q134 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                   have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                                                                   have q136 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q115 q64
                                                                   have q137 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q135 q124 q136
                                                                   have q138 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q137 q61 q131
                                                                   let q139 : (Hy ℝ) := hnatCast q3
                                                                   have q140 := Tropic.X.NF.scale q5 q128 q139 q129 q129 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_add _ _)) q133 q138
                                                                   have q141 := Tropic.Op.subRow q5 q139 (hnatCast (QN 505000000))
                                                                   have q142 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 505000000))
                                                                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q143 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q115 q64)
                                                                   have q144 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q142 q143
                                                                   have q145 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q144 q131
                                                                   have q146 := Tropic.X.NF.sub _ _ _ _ _ _ _ q141 q140 (Tropic.X.NF.atom q5 (hnatCast (QN 505000000))) q145
                                                                   have q151 := Tropic.Op.subRow q5 (hnatCast (QN 505000000)) q28
                                                                   have q152 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q153 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 505000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q153
                                                                   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ q151 (Tropic.X.NF.atom q5 (hnatCast (QN 505000000))) (Tropic.X.NF.atom q5 q28) q154
                                                                   have q156 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q28) (@QN_cast _))
                                                                   have q157 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q52 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q158 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q115 q64) (@Cash.Proof.node
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q52)
                                                                   have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q144 q157 q158
                                                                   have q161 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q162 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 2) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q161 q162 q74
                                                                   have q164 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q165 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q166 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q164 q165
                                                                   have q167 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q163 q166 q167
                                                                   have q173 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q175 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 q21 q24) q7) _ (@Tropic.Mag.ofOne q5 _ _ q39)
                                                                   have q177 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                          Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                          (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10
                                                                     (Tropic.fork q5 9 (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 7 q29 21 rfl rfl
                                                                   have q178 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                          Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                          (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10
                                                                     (Tropic.fork q5 9 (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 8 q30 21 rfl rfl
                                                                   have q179 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                          Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                          (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10
                                                                     (Tropic.fork q5 9 (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) 9 q31 21 rfl rfl
                                                                   have q182 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ _ _ (@Tropic.Mag.marked q5 _ _ q7 _ (@Tropic.spot_intro q5 _ 5 _ 21 rfl rfl)
                                                                     (@Tropic.Mag.rightMark q5 _ _ q7 q102)) 2) _ (@Tropic.Mag.times q5 _ _ _ q83 2)
                                                                   have q196 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q173 q76 q74
                                                                   have q197 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q198 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q197 q164 q74
                                                                   have q210 := fun (q208 : ¬Tropic.Good q5 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _))
                                                                     (Tropic.Step.sign_cover _ _ q208)
                                                                   let q211 := Tropic.Op.mul q5 q29 q7
                                                                   have q212 := Tropic.Step.prod_sign q5 q29 q7 q211 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q211) false false (Cash.NSARules.nat_nonneg (QN 504000000))
                                                                     (Classical.byContradiction q210)
                                                                   let q213 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                   have q214 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q215 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q52
                                                                   have q216 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q214 q215
                                                                   have q217 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q29 q7) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q7) q216
                                                                   have q218 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q29 q7) (@QN_cast _))
                                                                   have q219 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q214 q76 q74
                                                                   have q220 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q29 _ _ _ q217 q218) q219
                                                                   have q221 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q223 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q224 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q214 q223
                                                                   have q237 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                   have q245 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q24) fun h =>
                                                                                                       Tropic.Step.cost q5 q24)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => q22) fun h => Tropic.Step.cost q5 q7)))
                                                                                                       (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q28) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 10 (Tropic.fork q5 9
                                                                     (fun h => q31) fun h => q32) (Tropic.fork q5 11 (fun h => Scale.v (QS 503000000)) fun h => q33))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) 21 rfl rfl
                                                                   have q250 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q29 q7) (@QN_cast _))
                                                                   have q251 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps
                                                                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q213)
                                                                   have q252 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El
                                                                     (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                     (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q213))
                                                                   have q253 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q251 q164 q252
                                                                   have q255 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q213)
                                                                   have q256 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q173 q255
                                                                   have q259 := fun (q1 : ¬q3 ≤ J) => have q149 := (fun (q147 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q139 (hnatCast (QN 505000000)))) => q1 (@Iff.mpr _ _
                                                                     (@Tropic.X.Map.weak q5 _ _ q3 _) (@Tropic.Step.sign_cover q5 _ q147)) :); have q150 := (Tropic.X.D.good _ _ q28 _ _ _ q146 (Classical.byContradiction q149) :);
                                                                     have q160 := (Tropic.X.D.plus _ _ _ _ _ _ q150 (Tropic.X.D.good _ _ q28 _ _ _ q155 q156) q159 :); have q171 := (fun (q50 : ¬Tropic.Cmp q5 q21 q28 q31) =>
                                                                     have q73 := (Tropic.X.D.small q5 true q28 true q31 q65 q72 q50 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q73 q77)
                                                                     (Tropic.X.D.negate _ _ _ _ _ q116 q117) q120 :); have q169 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q121 q160 q168) (Tropic.X.NF.atom q5 q28) q152 :);
                                                                     (@Iff.mp (0 < q28) (¬Tropic.Good q5 true true q28) (Tropic.Op.ltNot q5 q6 q28) (@And.left _ _ (@Q_large _)) q169 :) :); have q176 := (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88) :); have q180 := (Tropic.Mag.ofMul _ _ _ _ q177 _ _ q178 _ _ q179 (@Eq.refl (NSA.Obj.El
                                                                     (fixed ℝ)) q31) q176 :); have q181 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 q21 q24) q7) _ q180 :); have q183 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.plus _ _ _ _ q175 _ q181) _ q182 :); have q188 := (fun (q184 : ¬Tropic.Cmp q5 q21 q30 q22) =>
                                                                     have q185 := (Tropic.X.D.small q5 false q30 false q22 q53 q58 q184 :); have q186 := (Tropic.Step.prod_right q5 q29 q30 q31 rfl (Tropic.X.D.donePos _ _ _ _ q185 q63) :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88) q186 :) :); have q191 := (fun (q189 : Tropic.Good q5 false false q30) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Step.prod_right q5 q29 q30 q31 rfl q189) :);
                                                                     have q192 := (Tropic.Mag.weak _ _ _ _ _ _ q178 _ _ q47 (Classical.byContradiction q188) q191 q103 :); have q193 := (Tropic.Mag.plus _ _ _ _ q192 _
                                                                     (@Tropic.Mag.weak q5 _ _ q21 q28 _ q110 q31 _ q179 (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88) q103) :); have q202 := (fun
                                                                     (q194 : Tropic.Good q5 false false q22) => have q195 := (Tropic.X.D.good q5 true q30 true q22 q53 q58 (Tropic.Step.of_zero q5 q22 true q194) :);
                                                                     have q199 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q195 q196) q63 q198 :); have q200 := (Tropic.Step.sign_zero q5 q30 (trop_hnatCast q2) q199 :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Step.prod_right q5 q29 q30 q31 rfl q200) :) :); have q207 := (fun
                                                                     (q205 : Tropic.Good q5 false false q29) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                                     (Tropic.Step.prod_left q5 q29 q30 q31 rfl q205) :); have q229 := (fun (q204 : ¬Tropic.Cmp q5 q21 q29 q7) => have q222 := (Tropic.X.D.small q5 true q29 true q7
                                                                     (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q213) (Tropic.X.NF.atom q5 q7) q204 :); have q225 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                     (Tropic.X.D.negate _ _ _ _ _ q222 q221) q220 q224 :); have q226 := (Tropic.X.D.doneNeg _ _ _ _ _ q225 (Tropic.X.NF.atom q5 q29) q164 :);
                                                                     have q227 := (Tropic.Step.prod_sign _ _ _ q211 rfl _ _ q226 (Classical.byContradiction q210) :); (Tropic.Step.prod_nz q5 q29 q7 q211 (@Eq.refl (NSA.Obj.El
                                                                     (fixed ℝ)) q211) q207 (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.sign_zero _ _ q212 q227) :) :); have q230 := (Tropic.Mag.weak _ _ _ _ _ _ q177 _ _ q46
                                                                     (Classical.byContradiction q229) q207 q103 :); have q234 := (fun (q174 : Tropic.Cmp q5 q21 q22 q7) =>
                                                                     have q203 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q46 q174 q202 q103 :); have q231 := (Tropic.Mag.plus _ _ _ _ q193 _ (Tropic.Mag.plus _ _ _ _ q203 _ q230) :);
                                                                     have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q110 q88 q27 _ (Tropic.Mag.plus _ _ _ _ q183 _ q231) (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :);
                                                                     have q233 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q86) q232 :); (Tropic.Mag.finish _ _ q233 :) :);
                                                                     have q235 := (Tropic.X.D.small q5 true q22 true q7 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q213) (Tropic.X.NF.atom q5 q7) q234 :);
                                                                     have q236 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q235 q221) (@Tropic.X.D.negate q5 _ q22 _ _
                                                                     (@Tropic.X.D.good q5 _ q22 _ _ _ q217 q218) q219) q224 :); have q243 := (fun (q49 : ¬Tropic.Cmp q5 q21 q22 q10) => have q172 := (Tropic.X.D.small _ true _ true q10 _
                                                                     (Tropic.X.NF.one q5) q49 :); have q238 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q172 q173) q236 q237 :);
                                                                     have q239 := (Tropic.X.D.good q5 true q30 true q22 q53 q58 (Tropic.X.D.doneNeg _ _ _ _ _ q238 q58 q198) :); have q240 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                     (Tropic.X.D.negate _ _ _ _ _ q239 q196) q63 q198 :); have q241 := (Tropic.Step.sign_zero q5 q30 (trop_hnatCast q2) q240 :); (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Step.prod_right q5 q29 q30 q31 rfl q241) :) :);
                                                                     have q244 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q39 (Classical.byContradiction q243) q202 (Tropic.Mag.leftMark _ _ _ _ q35) :); have q248 := (fun
                                                                     (q20 : Tropic.Cmp q5 q21 q7 q22) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ q47 q20 (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.leftMark _ _ _ _ q35) :);
                                                                     have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q46 q45 q27 _ (Tropic.Mag.plus _ _ _ _ q48 _ q244) q245 :); (Tropic.Mag.finish _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q43 q246) :) :); have q249 := (Tropic.X.D.small q5 true q7 true q22 q53 q58 q248 :); have q254 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                     (Tropic.X.D.negate _ _ _ _ _ q249 q196) (Tropic.X.D.good _ _ q7 _ _ _ q217 q250) q253 :); have q257 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                     (Tropic.X.D.plus _ _ _ _ _ _ q19 q254 q256) (Tropic.X.NF.atom q5 q7) q214 :);
                                                                     (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _)) q257 :)
                                                                   exact Classical.byContradiction q259)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                               rename_i qi1 _ _
                                                                                                               let q2 : (Hy ℝ) := hnatCast J
                                                                                                               let q3 := Scale.v locTier
                                                                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                               let q7 := Tropic.Step.one q6
                                                                                                               have q8 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509999900 rfl
                                                                                                               let q9 := Q 505000000
                                                                                                               have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 509999900) q7) (@Iff.refl _) (Q_gap q8)
                                                                                                               have q11 := Tropic.Step.cmp_link q6 q3 (Q 509999900) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                               have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                                                                                                               have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999900) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
                                                                                                               let q14 := Scale.R.val (Scale.res G q3)
                                                                                                               let q15 := q3 - q14
                                                                                                               let q16 := Tropic.Step.cost q6 q3
                                                                                                               have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                               let q18 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15)
                                                                                                                                                  (Tropic.fork q6 1 (fun h => q7) fun h => q16)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                  q3) fun h => Q 510000000) (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3)))
                                                                                                                                                  (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q14) (Tropic.fork q6 8 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q14) fun h => Q 509999900)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q2) fun h =>
                                                                                                                 Tropic.Step.cost q6 q9) (Tropic.fork q6 12 (fun h => q9) fun h => Tropic.Op.sub q6 q2 q9))) }
                                                                                                               have q19 := Tropic.spot_intro q6 q18 4 (Q 510000000) 11 rfl rfl
                                                                                                               have q20 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509999900) (Scale.v G))
                                                                                                               have q21 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) (@tall _ qi1)
                                                                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q20)
                                                                                                               have q22 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 11 4))))) 11 rfl rfl
                                                                                                               have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ q19 q13 q11 _ q21 q22
                                                                                                               have q25 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _
                                                                                                                 (@Tropic.spot_intro q6 q18 5 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
                                                                                                                 (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 6 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q6 q18 5 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                                                                               have q27 := Tropic.spot_intro q6 q18 6 (Tropic.Op.sub q6 2 q3) 11 rfl rfl
                                                                                                               have q28 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q3)) (Tropic.Op.leSub q6 2 q3) (Scale.two_le (QS 509999900))
                                                                                                               have q31 := fun (q24 : ¬Tropic.Promo q6 true q7 q3) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q24 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 11 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q28) :);
                                                                                                                 (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1)
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 1 (@Tropic.checked q6 q18 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                                                                               have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                                                                                               let q33 := Tropic.Step.two q6
                                                                                                               have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl)
                                                                                                                 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q32 q11) (@Tropic.Mag.leftMark q6 _ _ _ q20)
                                                                                                               have q37 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q4 q11 _ q34
                                                                                                                 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q35) :)
                                                                                                               have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q37)
                                                                                                               have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q38
                                                                                                               have q42 := Tropic.spot_intro q6 q18 9 (Q 509999900) 11 rfl rfl
                                                                                                               have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl)
                                                                                                               have q46 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q45)
                                                                                                               have q49 := fun (q47 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q47)
                                                                                                               have q54 := fun (q44 : Tropic.Cmp q6 q33 q16 q7) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q44 q49
                                                                                                                 (Tropic.Mag.twoMark q6 q9) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ q46 _ q50) (@Tropic.checked q6 q18 _ 11 rfl rfl) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _
                                                                                                                 (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q51 :);
                                                                                                                 have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ q42 q10 q11 _ q52
                                                                                                                 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :)
                                                                                                               have q55 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 q14)
                                                                                                               have q56 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q54) q49 q55
                                                                                                               have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ q45) _ (@Tropic.Mag.marked q6 q18 _ q9 _
                                                                                                                 (@Tropic.spot_intro q6 q18 11 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ q9 q14 (@Tropic.Mag.rootMark q6 _)))
                                                                                                               have q62 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                                                                                                               have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 503000000) q9 q7) (@Iff.refl _) (Q_gap q62)
                                                                                                               have q64 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q18 12 q9 11 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro q6 q18 11 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q63) q55
                                                                                                               have q67 := Tropic.spot_intro q6 q18 13 (Tropic.Op.sub q6 q2 q9) 11 rfl rfl
                                                                                                               have q68 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q9) (@QN_cast _))
                                                                                                               have q85 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q31)
                                                                                                               have q90 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q45)
                                                                                                               have q91 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl)
                                                                                                               have q94 := fun (q1 : ¬Grow (Scale.R.val (rich G)) q2 1) => have q73 := (fun (q71 : Tropic.Good q6 true true q2) =>
                                                                                                                 have q72 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (QN 505000000)) q71 :); (Tropic.Step.cmp_z q6 q14 q2 q7 q1 q72 :) :);
                                                                                                                 have q75 := (fun (q65 : ¬Tropic.Cmp q6 q33 q2 q9) => have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                 (Tropic.spot_intro q6 q18 12 q9 11 rfl rfl) q65 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 11 12))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q67 q68) :);
                                                                                                                 have q70 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ (@Tropic.Lin.radd q6 q18 _ _
                                                                                                                 (@Tropic.spot_intro q6 q18 13 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 12 q9 11 rfl rfl) q2 _
                                                                                                                 (Tropic.spot_intro q6 q18 10 q2 11 rfl rfl) (@Tropic.Op.subRow q6 q2 q9))) _ q69 :); (Tropic.Lin.finish q6 q18 true q2 true
                                                                                                                 (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q6 q18 10 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 11 13))))) q70 0 (@Tropic.checked q6 q18 _ 11 rfl rfl) q73 :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 10 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 12 q9 11 rfl rfl) (Classical.byContradiction q75)
                                                                                                                 (Tropic.Step.cmp_z q6 q14 q2 q7 q1) q55 :); have q77 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q64 _ q76) :);
                                                                                                                 have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro q6 q18 10 q2 11 rfl rfl) q1 q11 _ q77 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); have q80 := (fun
                                                                                                                 (q41 : Tropic.Promo q6 true q3 q14) => have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q18 _ q14 _
                                                                                                                 (@Tropic.spot_intro q6 q18 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ q9 q14 (@Tropic.Mag.rootMark q6 _))) _
                                                                                                                 (@Tropic.Mag.weak q6 q18 _ q33 q14 _ (Tropic.spot_intro q6 q18 7 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 8 _ 11 rfl rfl)
                                                                                                                 (@Tropic.Step.cost_lb q6 q14) (@Tropic.Step.cmp_link q6 q33 q3 q14 (@Tropic.Step.promo_cmp q6 q3 q14 _ q41)
                                                                                                                 (Tropic.Step.cmp_link _ q33 _ _ q32 q11)) (@Tropic.Mag.twoMark q6 _)) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _
                                                                                                                 (@Tropic.Mag.weak q6 q18 _ q33 q3 _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q14 _
                                                                                                                 (Tropic.spot_intro q6 q18 7 q14 11 rfl rfl) (@Tropic.Step.promo_cmp q6 q3 q14 _ q41)
                                                                                                                 (Tropic.Step.cmp_link _ q33 _ _ q32 q11) q55) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q57) (@Tropic.checked q6 q18 _ 11 rfl rfl) :);
                                                                                                                 have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                                                                                 (Tropic.Step.cmp_z _ _ _ _ q10) q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ q42 q10 q11 _ q59 (@Tropic.checked q6 q18 _ 11 rfl rfl) :);
                                                                                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q78) :) :); have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro q6 q18 7 q14 11 rfl rfl) q80 :); have q87 := (fun (q40 : ¬Tropic.Promo q6 true q3 q15) =>
                                                                                                                 have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q15 11 rfl rfl) q40 :);
                                                                                                                 have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q81 (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 11 0))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q3 _
                                                                                                                 (@Tropic.Lin.radd q6 q18 q15 _ (@Tropic.spot_intro q6 q18 0 q15 11 rfl rfl) q14 _
                                                                                                                 (@Tropic.spot_intro q6 q18 7 q14 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl)
                                                                                                                 (@Tropic.Op.subRow q6 q3 q14))) _ q83 :); (Tropic.Lin.finish q6 q18 true q3 true (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                                                 (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                 (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q84 0
                                                                                                                 (@Tropic.checked q6 q18 _ 11 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87) :);
                                                                                                                 have q89 := (Tropic.Step.cmp_link _ q33 _ _ q88 (Tropic.Step.cmp_link _ q33 _ _ q32 q11) :);
                                                                                                                 have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) _ (@Tropic.Mag.plus q6 q18 _ _
                                                                                                                 (@Tropic.Mag.weak q6 q18 _ q33 q16 _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q3 _
                                                                                                                 (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q54) q49 (@Tropic.Mag.twoMark q6 _)) _
                                                                                                                 (@Tropic.Mag.weak q6 q18 _ q33 q3 _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q15 _
                                                                                                                 (Tropic.spot_intro q6 q18 0 q15 11 rfl rfl) q88 (Tropic.Step.cmp_link _ q33 _ _ q32 q11) (@Tropic.Mag.twoMark q6 _))) :);
                                                                                                                 have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q39 q89 _ q92 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :)
                                                                                                               exact Classical.byContradiction q94))

theorem full_inv (p) (req : p ∈ source) :
    (z.X full).pull (align (echo (place k) p)) ≈ᵣ[rich G] z.X full :=
  z.invariant key script small k p req _ (preserves_all p) _ (by
    intro j i
    rw [mem_oppSet]
    simp
    (suffices q0 : ∀ {x23 : Type}, ∀ (x24 : x23), @Not (@Membership.mem x23 (Finset x23) _ ∅ x24) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instEmptyCollectionEl._proof_1 I) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q7 q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); have q14 := (Transfer.finish _ _
          (Transfer.tr_not _ _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.discharge _ _ _ _ _ q3 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
        exact Transfer.doneClose _ _ q18); rename_i qc2 _ _; clear I qc2 source script small k full_inv p req i; intro I i); simp)

include base

/-- Symmetries at launch tray. -/
theorem marked : Marked k source (perform k) d := by
  constructor
  · exact fun p => ⟨_, z.d_spin key base p⟩
  · intro p u b; rw [perform,sew_place]; exact z.d_spin key base _ _ _
  · intro p w l ok r hit
    rw [base,call,readSign_plus]
    exact z.follows _ _ _ _ (z.full_inv key script small k p w)
      (z.invariant key script small k p w _ ok _ hit)
  · intro p w l ok r hit
    rw [base,call,readSign_minus]
    exact z.follows _ _ _ _ (z.full_inv key script small k p w)
      (z.invariant key script small k p w _ ok _ (fun j i => by
        rw [mem_oppSet,mem_oppSet,hit]))
