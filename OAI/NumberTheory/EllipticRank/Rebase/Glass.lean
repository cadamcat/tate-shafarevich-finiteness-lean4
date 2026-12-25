-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Ember
public import OAI.NumberTheory.EllipticRank.Rebase.Shade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

section

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Sends.kernel_within (h : Sends r s f f') (hr : Frames r L U) (hs : Frames s K V)
    {D} (i : K ⊓ f.image D ≤ f.image (L ⊓ D)) :
    r.down D ⊓ f'.ker ≤ r.down (D ⊓ f.ker) := by
  intro _ _ a
  obtain ⟨d,k⟩ := Sub.mem_inf.mp a
  obtain ⟨x,d,m⟩ := mem_down.mp d
  obtain ⟨l,p,e⟩ := Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
    ⟨(hs.lower_iff (h.sends m)).mpr (Hom.mem_ker.mp k), f.mem_image_of_mem d⟩
  obtain ⟨c,d'⟩ := Sub.mem_inf.mp p
  exact mem_down.mpr ⟨x-l,Sub.mem_inf.mpr ⟨D.sub_mem d d', by simp [e]⟩,
    by simpa using m.sub (hr.lower.mpr c)⟩

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s t p k} (h : z.Pairing s t p k)
include h

theorem lo_ker : (b.paper.lo s t p).ker = (b.ry s p .canon).down (z.lo s t p).ker :=
  (b.sends_lo ⟨_,h⟩).ker (b.fy h.low h.has _) (b.fl h) inf_le_right

theorem hi_ker : (b.paper.hi s t p).ker = (b.ry t p .canon).down (z.hi s t p).ker :=
  (b.sends_hi ⟨_,h⟩).ker (b.fy h.high h.has _) (b.fl h)
    (inf_le_right.trans (b.syncL.hi h).ge)

theorem layer_kernel {w} (ws : w ≤ s) (j : w.I = s.I) :
    (b.paper.lo s t p).ker ⊓ (b.paper.resY s w p .canon).ker ≤
      (b.ry s p .canon).down ((z.lo s t p).ker ⊓ (z.resY s w p .canon).ker) := by
  have i : z.Pairing w t p k :=
    ⟨h.low.mono ws,h.high,h.has,h.pos,
      by rw [Slot.a,Slot.a,j]; exact h.left, by rw [Slot.b,Slot.b,j]; exact h.right⟩
  rw [b.lo_ker h]
  apply (b.sends_resY h.low h.has ws b.paper.valid_canon).kernel_within
    (b.fy h.low h.has _) (b.fy i.low h.has _)
  rw [b.syncL.res_lo h ws i]
  exact inf_le_inf le_rfl (z.res_lo_ker h ws le_rfl i)

theorem paired {x} (hx : b.paper.Width x) (e : (s.t + t.t) * p.log = x) :
    ((b.paper.ey s p x).pair (b.paper.ey t p x)).image (b.paper.arc p x s.a s.b).range =
      ((b.paper.lo s t p).copair (-(b.paper.hi s t p))).ker := by
  have pair := ((b.sends_ey h.low h.has hx).pair (b.sends_ey h.high h.has hx)).comp
    (b.sends_arc h.has hx s.a_pos s.b)
  have cop := (b.sends_lo ⟨_,h⟩).copair (b.sends_hi ⟨_,h⟩).neg
  have fr := (b.fy h.low h.has .canon).prod (b.fy h.high h.has .canon)
  rw [Hom.range, ← Hom.image_comp, Hom.image_top,
    pair.range (b.ff (b.slim hx) h.has), Hom.image_comp, b.syncU.joint h e, fr.down_cap,
    cop.ker fr (b.fl h)]
  apply le_trans inf_le_right
  intro _ _ j
  obtain ⟨v,d,rfl⟩ := Hom.mem_image.mp j
  exact Hom.mem_image.mpr ⟨v.pair 0, by simp [d], by simp⟩

omit [Rooted z] in
/-- A fare bounded above by the high kernel threshold is moderate. -/
theorem hi_safe {e : ℕˢ} (j : z.fare p e ≤ₐ[z.sharp.v] (s.t - t.t / (p.num ^ k)) * p.log) :
    z.Seat e := by
  have n : 0 < p.num ^ k := by
    have hp := p.num_pos
    (suffices q0 : ∀ {x10 : Nat.Primes}, (@LT.lt ℝ _ 0 (Nat.cast x10.val)) → ∀ {x12 : ℕ}, @LT.lt ℝ _ 0 (Nat.cast x10.val ^ x12) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q16 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (HPrime.num p) k
        have q30 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q28 := (fun
          (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
          (HPrime.nat._proof_1 p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 i).val) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q1)
          (q12 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q11.run i)).val)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage)
          (@Transfer.tr_std q11.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ p q2 q3 q11))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (HPrime.num p) _ (fun i => Nat.cast (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q17) :); have q25 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage k q13) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13 q18 q14 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p ^ k) _ (fun i => Nat.cast (q2 (q11.run i)).val ^ q13 i) q15
          (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 _ (q12 q22) (q13 q22) :);
          (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q25 :) :); (Transfer.dischargeProof _ _ _ hp _ q10 q27 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q28 :)
        exact Transfer.doneClose _ _ q30); clear p k h hi_safe j hp; intro p hp k); positivity
  have u : 0 ≤ t.t / (p.num ^ k) := div_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Slot.t t)
                                                    have q7 := fun (q2 : ¬Tropic.Good q4 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) q5 (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q2)
                                                    have q8 := fun (q1 : ¬0 ≤ Slot.t t) => q1 (Classical.byContradiction q7)
                                                    exact Classical.byContradiction q8)) n.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 : (Hy ℝ) := hintCast (hnatCast e)
   let q7 := q6 * HPrime.log p
   let q8 := q2.toSettings
   let q9 : (Hy ℝ) := hnatCast q8.n
   let q10 := q7 / q9
   let q11 := Slot.t s - Slot.t t / HPrime.num p ^ k
   let q12 := q11 * HPrime.log p
   let q13 := Tropic.Step.one q5
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 := Tropic.Op.inv q5 2
   let q16 := Params.slotCap q2
   let q17 := Params.floorWide q2
   let q18 := Scale.v (Params.d q2)
   let q19 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => max (Params.fare q2 p (hnatCast e) - q12) 0) (Tropic.fork q5 1 (fun h => q13) fun h => q6))
                                      (Tropic.fork q5 3 (fun h => Tropic.Op.inv q5 q9) (Tropic.fork q5 4 (fun h => q6 / q9) fun h => HPrime.log p))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q7) (Tropic.fork q5 7 (fun h => q10) fun h =>
                                      Params.fare q2 p (hnatCast e) - q12)) (Tropic.fork q5 9 (fun h => q12) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 (max (Params.fare q2 p (hnatCast e) - q12) 0) (Params.fare q2 p (hnatCast e) - q12))
                                      fun h => 1 / 2)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q15) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) fun h => Tropic.Op.sub q5
     (Slot.t s) q16)) (Tropic.fork q5 15 (fun h => q16) (Tropic.fork q5 16 (fun h => Slot.t s) fun h => q11))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => Slot.t t / HPrime.num p ^ k) (Tropic.fork q5 19 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q17)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q17) (Tropic.fork q5 22 (fun h => q18) fun h => Tropic.Step.cost q5 q18)))) }
   have q20 := Tropic.spot_intro q5 q19 8 (Params.fare q2 p (hnatCast e) - q12) 23 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q19 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 7 q10 23 rfl rfl) (Tropic.Op.subRow q5 q10 q12)
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 10 _ 23 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q19 0 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q23 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q8.h) (Scale.v q8.G) q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q8))
   have q26 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q13 (@And.right _ _ (@And.right _ _ (@Settings.on_G q8))) (Tropic.Step.cmp_z _ _ _ _ q25)
   have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl)
   let q28 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q18 q16) q17
   have q31 := Tropic.spot_intro q5 q19 5 (HPrime.log p) 23 rfl rfl
   have q36 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q13 2) (Tropic.Op.oneRow q5)
   have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q19 11 (1 / 2) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 12 q15 23 rfl rfl) _ _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 13 _ 23 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q5 q19 11 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q39 := Tropic.spot_intro q5 q19 13 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 23 rfl rfl
   have q40 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q43 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
   have q45 := fun (q35 : ¬Tropic.Promo q5 true q15 (HPrime.log p)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q35) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q39 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q38) _ q41 :);
     (Tropic.Lin.finish q5 q19 true q15 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q5 q19 12 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q42 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q43) :)
   have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
   have q49 := fun (q47 : Tropic.Good q5 false false q15) => Tropic.Op.scalePos _ _ _ _ q43 (Tropic.Step.of_zero _ _ true q47)
   let q50 := Tropic.Step.two q5
   have q55 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q8.sharp) q9 (hnatCast q8.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q8))
   have q57 := fun (q54 : Tropic.Good q5 false false (Tropic.Op.inv q5 q9)) => have q56 := (Iff.mp (@Tropic.Step.inv_good q5 q9 _ rfl _ _) q54 :); (Tropic.Step.cmp_z _ _ _ _ q55 q56 :)
   have q64 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q28 _ q17 (@Tropic.Mag.rootMark q5 q28))
   have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 19 _ 23 rfl rfl) q64
   let q67 := Scale.v q8.u
   have q68 := @Iff.mp _ (¬Tropic.Cmp q5 q67 q16 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q69 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q5 q19 15 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 19 _ 23 rfl rfl) (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q5 q28)
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 14 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q5 q19 15 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 16 _ 23 rfl rfl)
     (@Tropic.Op.subRow q5 _ q16)) _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q11 _ (Tropic.spot_intro q5 q19 17 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 18 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 16 _ 23 rfl rfl)
     (@Tropic.Op.subRow q5 _ _)))
   have q75 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q16)) (Tropic.Op.leSub q5 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ (@Params.Pairing.low q2 s t p k h)))
   have q76 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q19 14 _ 23 rfl rfl) q75
   have q77 := Tropic.spot_intro q5 q19 18 (Slot.t t / HPrime.num p ^ k) 23 rfl rfl
   have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q76 (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Lin.ofGood _ _ true q11 false _ _ q77 u)
   have q82 := fun (q80 : ¬Tropic.Good q5 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.sign_cover _ _ q80)
   have q96 := @Iff.mp _ (¬Tropic.Cmp q5 q16 q17 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 21 _ 23 rfl rfl) (@Tropic.Mag.rightMark q5 q28 _ q17 (@Tropic.Mag.rootMark q5 q28))
   have q98 := @Iff.mp _ (¬Tropic.Cmp q5 q67 q17 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q99 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q5 q19 20 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 21 _ 23 rfl rfl) (Tropic.Step.cost_lb q5 q17) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q5 q28)
   have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q27) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99)
   have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 20 q17 23 rfl rfl) q96 q26 _ q100 (@Tropic.checked q5 q19 _ 23 rfl rfl)
   have q102 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q18 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q103 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q28 _ q17 (@Tropic.Mag.rootMark q5 q28))
   have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 23 _ 23 rfl rfl) q103
   have q105 := Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.weak q5 q19 q28 q50 q18 _ (Tropic.spot_intro q5 q19 22 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 23 _ 23 rfl rfl) (@Tropic.Step.cost_lb q5 q18)
     (@Tropic.Step.cmp_z q5 q17 q18 q13 q102) (Tropic.Mag.twoMark q5 q28))
   have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q27) _ q105
   have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 22 q18 23 rfl rfl) q102 q26 _ q106 (@Tropic.checked q5 q19 _ 23 rfl rfl)
   have q113 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q19 10 _ 23 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q126 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q19 12 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) _ _ q43
   have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q19 _ q37 2) _ (@Tropic.Lin.rzTimes q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q39 _ _ q31 _ _ (Tropic.spot_intro q5 q19 11 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2)
   have q128 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q126 _ q127)
   have q130 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (@Tropic.Lin.ofGood q5 q19 _ q13 _ _ _ q39 q40) 2
   have q133 := fun (q125 : ¬Tropic.Cmp q5 q50 q13 (HPrime.log p)) => have q129 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q31 q125) 2 :);
     have q131 := (Tropic.Lin.plus _ _ _ _ _ q128 _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q130) :);
     (Tropic.Lin.finish q5 q19 true q13 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 23 12)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2))) q131 0 (@Tropic.checked q5 q19 _ 23 rfl rfl)
        (Tropic.Step.pos_one q5) :)
   have q134 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) _ _ q31 (Classical.byContradiction q133) q26 (Tropic.Mag.twoMark q5 (Scale.v q8.sharp))
   have q137 := Tropic.spot_intro q5 q19 0 (max (Params.fare q2 p (hnatCast e) - q12) 0) 23 rfl rfl
   have q138 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q8.sharp) q13 (max (Params.fare q2 p (hnatCast e) - q12) 0)) (@Iff.refl _) j
   have q139 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) 23 rfl rfl
   have q141 := fun (q1 : ¬Params.Seat q2 e) => have q29 := (Tropic.Mag.ofUnit _ _ q28 _ (@Tropic.Mag.ofMul q5 q19 q6 _ (@Tropic.spot_intro q5 q19 2 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 3 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 4 _ 23 rfl rfl) (@Tropic.Op.divRow q5 q6 q9) (@Tropic.Step.cmp_z q5 q18 _ q13 q1)) :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q27) _ q29 :); have q34 := (fun
     (q32 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_z q5 q18 (q6 / q9) q13 q1 (@Tropic.Step.prod_left q5 q6 _ _ (@Tropic.Op.divRow q5 q6 q9) q32) :); have q51 := (Tropic.Step.prod_nz q5 q6 (HPrime.log p) q7 rfl q34
     (Tropic.Step.cmp_link _ q50 _ _ q46 q49) :); have q52 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q19 2 q6 23 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q5 q19 6 q7 23 rfl rfl) rfl q51 :); have q53 := (Tropic.Mag.ofUnit _ _ q28 _
     (Tropic.Mag.negUnit _ _ _ q52) :); have q58 := (Tropic.Step.prod_nz _ q7 _ q10 (Tropic.Op.divRow q5 q7 q9) q51 q57 :); have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q19 6 q7 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 3 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 7 q10 23 rfl rfl) (Tropic.Op.divRow q5 q7 q9) q58 :); have q60 := (Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q59) :);
     have q61 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q53 _ q60) :); have q109 := (fun (q24 : Tropic.Promo q5 true q10 q12) => have q62 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q58 :);
     have q63 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q19 17 q11 23 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q5 q19 9 q12 23 rfl rfl) rfl q62 :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q63) _ q65 :);
     have q70 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q5 q19 7 q10 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 9 q12 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q58 (Tropic.Mag.twoMark q5 q28) :); have q84 := (fun
     (q79 : Tropic.Good q5 true true q11) => have q83 := (Tropic.Step.prod_sign q5 q11 (HPrime.log p) q12 rfl true false q79 (Classical.byContradiction q82) :); (Tropic.Step.promo_sign _ _ _ _ q24 q83 :) :); have q86 := (fun
     (q71 : ¬Tropic.Promo q5 true q11 q16) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 15 q16 23 rfl rfl) q71 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q72)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q73 :); (Tropic.Lin.finish q5 q19 true q11 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q5 q19 17 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 14))) (Tropic.Pack.spot (Nat.pow 23 18)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) q84 :) :); have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :);
     have q91 := (fun (q88 : Tropic.Good q5 false false q11) => have q89 := (Tropic.Step.prod_left q5 q11 (HPrime.log p) q12 rfl q88 :); (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q58 q89 :) :);
     have q92 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q5 q19 17 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 15 q16 23 rfl rfl) q87 q91 (Tropic.Mag.twoMark q5 q28) :); have q93 := (Tropic.Mag.plus _ _ _ _ q69 _
     (Tropic.Mag.plus _ _ _ _ q70 _ q92) :); have q94 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q66 _ q93) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 4 _ 23 rfl rfl) q1 q26 _ q94 (@Tropic.checked q5 q19 _ 23 rfl rfl) :); have q108 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q101) q107 :); (Tropic.Mag.finish _ _ q108 :) :);
     have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q12 23 rfl rfl) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q110 :); have q118 := (fun
     (q115 : Tropic.Good q5 true true q10) => have q116 := (Tropic.Step.sign_zero q5 q10 (Params.fare_nonneg q2 p e) q115 :); (Tropic.Step.prod_nz _ q7 _ _ (Tropic.Op.divRow q5 q7 q9) q51 q57 q116 :) :); have q120 := (fun
     (q3 : ¬Tropic.Promo q5 true q10 (max (Params.fare q2 p (hnatCast e) - q12) 0)) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q19 0 _ 23 rfl rfl) q3 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 0))) q112 (Tropic.Pack.spot (Nat.pow 23 10)) q113 :); (Tropic.Lin.finish q5 q19 true q10 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro q5 _ 7 q10 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q114) 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) q118 :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q120) :); have q122 := (Tropic.Mag.ofUnit _ _ (Scale.v q8.sharp) _ (@Tropic.Mag.ofMul q5 q19 q6 _ (Tropic.spot_intro q5 q19 2 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 3 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 4 _ 23 rfl rfl) (@Tropic.Op.divRow q5 q6 q9) (@Tropic.Step.cmp_z q5 q18 _ q13 q1)) :); have q123 := (Tropic.Mag.strong _ _ (Scale.v q8.sharp) _ _ _ (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 4 _ 23 rfl rfl) q1 q26 :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ q27) _ (Tropic.Mag.plus _ _ _ _ q122 _ q123) :); have q135 := (Tropic.Mag.plus _ _ _ _ q134 _
     (@Tropic.Mag.weak q5 q19 _ q50 q10 _ (Tropic.spot_intro q5 q19 7 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 0 _ 23 rfl rfl) q121 q58 (Tropic.Mag.twoMark q5 (Scale.v q8.sharp))) :); have q136 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (Tropic.Mag.negUnit _ _ _ q52)) _ (@Tropic.Mag.ofUnit q5 q19 _ _ (Tropic.Mag.negUnit _ _ _ q59))) _ q135 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ q137 _ _
     (Tropic.spot_intro q5 q19 1 q13 23 rfl rfl) q138 (Tropic.Step.cmp_link _ q50 _ _ q121 q58) _ (Tropic.Mag.plus _ _ _ _ q124 _ q136) q139 :); (Tropic.Mag.finish _ _ q140 :)
   exact Classical.byContradiction q141)

omit h in
instance glass : LensPage b.paper where
  lo_surj i := (b.sends_lo ⟨_,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
  hi_surj i := (b.sends_hi ⟨_,i⟩).surj (b.fy i.high i.has _) (b.fl i) (b.syncU.hi i)
  dim_Lens_mass i := (b.fl i).dim.trans (by
    rw [b.syncU.dim_glaze i,b.syncL.dim_glaze i,← sub_mul]; rfl)
  lo_ey i hx := ((b.sends_lo ⟨_,i⟩).comp (b.sends_ey i.low i.has hx)).eq
    ((b.sends_hi ⟨_,i⟩).comp (b.sends_ey i.high i.has hx)) (z.lo_ey i (b.width hx))
  ey_joint i := b.paired i
  le_lo_ker i := by
    rw [b.lo_ker i, ← b.rollY i.low i.has b.paper.valid_canon]
    exact down_mono _ (z.le_lo_ker i)
  lo_ker_le i := by
    rw [b.lo_ker i, ← b.rollY i.low i.has b.paper.valid_canon]
    exact down_mono _ (z.lo_ker_le i)
  le_hi_ker i j := by
    rw [b.hi_ker i, (b.sends_pow i.high i.has b.paper.valid_canon _).range (b.fy i.high i.has _)]
    exact down_mono _ ((Hom.image_le_range ..).trans (z.le_hi_ker i (b.near_le j)))
  hi_ker_le i j := by
    rw [b.hi_ker i,
      b.pow_down i.high i.has b.paper.valid_canon (hi_safe (z := z) i (b.near_le j))]
    exact down_mono _ (z.hi_ker_le i (b.near_le j))
  lo_ker_layer i ws same := by
    rw [← b.rollY i.low i.has b.paper.valid_canon]
    exact (b.layer_kernel i ws same).trans (down_mono _ (z.lo_ker_layer i ws same))
  focus_comm i a d j := by
    have f := b.sends_focus ⟨_,i,a,d,j⟩
    have g := z.focus_comm i a d j
    exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
      ((b.sends_lo ⟨_,j⟩).comp (b.sends_resY i.low i.has a b.paper.valid_canon)) g.1,
      (f.comp (b.sends_hi ⟨_,i⟩)).eq
      ((b.sends_hi ⟨_,j⟩).comp (b.sends_resY i.high i.has d b.paper.valid_canon)) g.2⟩
  beam_comm i a c u v j := by
    have f := b.sends_beam ⟨_,i,a,c,u,v,j⟩
    have g := z.beam_comm i a c u v j
    have m := b.paper.valid_canon
    exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
      ((b.sends_lo ⟨_,i⟩).comp (b.sends_fly i.low i.has m m
        (z.flies_coherent a u le_rfl le_rfl _))) g.1,
      (f.comp (b.sends_hi ⟨_,i⟩)).eq
      ((b.sends_hi ⟨_,i⟩).comp (b.sends_fly i.high i.has m m
        (z.flies_coherent c v le_rfl le_rfl _))) g.2⟩

end Span

end OAI.NumberTheory.RankCircuits.Square
