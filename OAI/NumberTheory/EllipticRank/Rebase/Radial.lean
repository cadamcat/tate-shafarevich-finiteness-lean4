-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Lens.Local
public import OAI.NumberTheory.EllipticRank.Rebase.Contract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

def Slot.Carve (s S : Slot) :=
  S.a ≤ s.a ∧ s.b ≤ S.b ∧ s.t = S.t

namespace Slot.Carve
variable {s S : Slot} (h : s.Carve S)
include h

theorem cell : S.Cell s.a s.b := ⟨h.1,s.lt.le,h.2.1⟩
theorem t : s.t = S.t := h.2.2

theorem le : s ≤ S := (le_def ..).mpr ⟨HB.subset.mpr ⟨h.1,h.2.1⟩,h.t.le⟩

theorem muOn : S.muOn s.a s.b = s.mu := by
  rw [h.cell.muOn,← h.t,← muOn_full,s.full.muOn]

theorem nuOn : S.nuOn s.a s.b = s.nu := by rw [h.cell.nuOn,← h.t,nu]

theorem mod {g : Scale} (hg : S.Mod g) : s.Mod g := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                        let q5 := Tropic.Step.one q4
                                                        let q7 := HB.a (I s)
                                                        let q9 := HB.a (I S)
                                                        let q10 := Tropic.Step.zero q4
                                                        have q11 := Tropic.Step.inv_good q4 q9 ((a S)⁻¹) rfl true true
                                                        have q12 := Tropic.Step.inv_good q4 q9 ((a S)⁻¹) rfl false false
                                                        have q15 := fun (q8 : Tropic.Good q4 false false q9) => have q13 := (Tropic.Step.of_zero q4 ((a S)⁻¹) true (Iff.mpr q12 q8) :);
                                                          (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (HB.a_pos (I S)) (Iff.mp q11 q13) :)
                                                        have q16 := Tropic.Step.cmp_link q4 (Scale.v g) q9 q5 (@And.left _ _ hg) q15
                                                        let q18 := Tropic.Step.two q4
                                                        have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q20 := 2 * a S
                                                        have q21 := Tropic.Op.scaleMul q4 2 q9 q20 1 2 rfl (Tropic.Op.castRow q4 2)
                                                        let q22 := Tropic.Op.sub q4 q9 q7
                                                        let q23 := (a s)⁻¹
                                                        let q24 := Tropic.Op.sub q4 (HB.b (I S)) q20
                                                        let q25 := Tropic.Op.sub q4 (HB.b (I s)) (HB.b (I S))
                                                        let q26 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Slot.t s) fun h => Slot.t S))
                                                                                           (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q22) fun h => q7) (Tropic.fork q4 5 (fun h => q9) fun h => q23))) (Tropic.fork q4 10 (Tropic.fork q4 8
                                                          (Tropic.fork q4 7 (fun h => (a S)⁻¹) fun h => Tropic.Op.sub q4 (HB.b (I s)) q7) (Tropic.fork q4 9 (fun h => HB.b (I s)) fun h => q20)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h =>
                                                          q24) fun h => HB.b (I S)) (Tropic.fork q4 13 (fun h => q25) fun h => Tropic.Op.sub q4 (Slot.t s) (Slot.t S)))) }
                                                        have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q26 10 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) _ _ q21
                                                        have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 4 q7 19 rfl rfl) _ _
                                                          (@Tropic.spot_intro q4 _ 9 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q7))) _ (Tropic.Lin.rzNeg _ _ _ q27)
                                                        have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzPlus q4 q26 _ (@Tropic.Lin.radd q4 q26 q24 _ (@Tropic.spot_intro q4 q26 11 q24 19 rfl rfl) q20 _
                                                          (Tropic.spot_intro q4 q26 10 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q26 12 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q20)) _ (@Tropic.Lin.radd q4 q26 q25 _
                                                          (@Tropic.spot_intro q4 q26 13 q25 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q26 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q26 9 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                        have q32 := fun (q30 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (I s)) q7)) => Iff.mp (Tropic.Op.ltNot q4 q7 (HB.b (I s))) (HB.lt (I s)) (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q4 _ q7) (@Tropic.Step.sign_cover q4 _ q30))
                                                        have q33 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q26 8 _ 19 rfl rfl) (Classical.byContradiction q32)
                                                        have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q29) (Tropic.Pack.spot (Nat.pow 19 8)) q33
                                                        have q37 := @Iff.mp _ (Tropic.Good q4 true true q24) (Tropic.Op.leSub q4 (HB.b (I S)) q20) (Params.b_le S)
                                                        have q38 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q26 11 q24 19 rfl rfl) q37
                                                        have q39 := @Iff.mp _ (Tropic.Good q4 true true q25) (Tropic.Op.leSub q4 (HB.b (I s)) (HB.b (I S))) (And.left (And.right h))
                                                        have q40 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q26 13 q25 19 rfl rfl) q39
                                                        have q41 := Tropic.Lin.plus q4 q26 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q40
                                                        have q44 := fun (q17 : ¬Tropic.Cmp q4 q18 q7 q9) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) q17 :);
                                                          have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q35 2 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q34 _
                                                          (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) :); (Tropic.Lin.finish q4 q26 true q7 true (Tropic.Pack.spot (Nat.pow 19 4)) (@Tropic.spot_intro q4 _ 4 q7 19 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 5)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) q42 0
                                                                                                       (@Tropic.checked q4 q26 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q10 q7) (@HB.a_pos _)) :)
                                                        have q49 := fun (q45 : Tropic.Good q4 false false q7) => have q46 := (Iff.mpr (Tropic.Step.inv_good q4 q7 q23 rfl false false) q45 :); have q47 := (Iff.mp
                                                          (Tropic.Step.inv_good q4 q7 q23 rfl true true) (Tropic.Step.of_zero q4 q23 true q46) :);
                                                          (@Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 q10 q7) (HB.a_pos (I s)) q47 :)
                                                        have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q26 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) (Classical.byContradiction q44) q49
                                                          (Tropic.Mag.twoMark q4 (Scale.v g))
                                                        have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ q9 _ (@Tropic.spot_intro q4 _ 5 q9 19 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 19 rfl rfl) (@And.left _ _ hg) q15
                                                          (@Tropic.Mag.rootMark q4 _)) _ q50
                                                        have q53 := fun (q6 : ¬Tropic.Cmp q4 (Scale.v g) q7 q5) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 19 rfl rfl) _ _
                                                          (@Tropic.spot_intro q4 _ 4 q7 19 rfl rfl) q6 q16 _ q51 (@Tropic.checked q4 q26 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
                                                        have q55 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 7 ((a S)⁻¹) 19 rfl rfl) rfl q15
                                                        have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q26 _ _ (@Tropic.Mag.negUnit q4 q26 _ (@Tropic.Mag.ofInv q4 q26 q7 _ (Tropic.spot_intro q4 q26 4 q7 19 rfl rfl) q23 _
                                                          (Tropic.spot_intro q4 q26 6 q23 19 rfl rfl) rfl q49))) _ (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q55)
                                                        have q59 := fun (q57 : Tropic.Good q4 false false (a S)⁻¹) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (HB.a_pos (I S)) (@Iff.mp _ _ q11
                                                          (@Tropic.Step.of_zero q4 _ _ q57))
                                                        have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q26 7 ((a S)⁻¹) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 0 q5 19 rfl rfl) (And.left (@And.right _ _ hg)) q59
                                                          (Tropic.Mag.rootMark q4 (Scale.v g))
                                                        have q63 := @Iff.mp _ (Tropic.Good q4 true true q22) (Tropic.Op.leSub q4 q9 q7) (And.left h)
                                                        have q64 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q26 3 q22 19 rfl rfl) q63
                                                        have q68 := fun (q61 : ¬Tropic.Cmp q4 q18 q9 q7) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q26 4 q7 19 rfl rfl) q61 :);
                                                          have q65 := (Tropic.Lin.plus q4 q26 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q64 :);
                                                          have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q26 _ q9 _ (@Tropic.Lin.radd q4 q26 q22 _ (@Tropic.spot_intro q4 q26 3 q22 19 rfl rfl) q7 _
                                                          (Tropic.spot_intro q4 q26 4 q7 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) (@Tropic.Op.subRow q4 q9 q7))) _ q65 :);
                                                          (Tropic.Lin.finish q4 q26 true q9 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q66 0 (@Tropic.checked q4 q26 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q10 q9) (HB.a_pos (I S))) :)
                                                        have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q26 5 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 4 q7 19 rfl rfl) (Classical.byContradiction q68) q15
                                                          (Tropic.Mag.twoMark q4 (Scale.v g))
                                                        have q70 := Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q60 _ q69)
                                                        have q72 := fun (q54 : ¬Tropic.Cmp q4 (Scale.v g) q23 q5) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q26 0 q5 19 rfl rfl) _ _
                                                          (Tropic.spot_intro q4 q26 6 q23 19 rfl rfl) q54 q16 _ q70 (@Tropic.checked q4 q26 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
                                                        have q78 := fun (q76 : Tropic.Good q4 false false (Slot.t S)) => @Iff.mp (0 < Slot.t S) (¬Tropic.Good q4 true true (Slot.t S)) (Tropic.Op.ltNot q4 q10 (Slot.t S)) (t_pos S)
                                                          (Tropic.Step.of_zero q4 (Slot.t S) true q76)
                                                        have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q26 2 (Slot.t S) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 0 q5 19 rfl rfl) (And.right (@And.right _ _ hg)) q78
                                                          (Tropic.Mag.rootMark q4 (Scale.v g))
                                                        have q82 := Tropic.spot_intro q4 q26 14 (Tropic.Op.sub q4 (Slot.t s) (Slot.t S)) 19 rfl rfl
                                                        have q83 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@And.right _ _ (And.right h)))
                                                        have q87 := fun (q80 : ¬Tropic.Cmp q4 q18 (Slot.t s) (Slot.t S)) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q26 2 (Slot.t S) 19 rfl rfl) q80 :);
                                                          have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _
                                                          (Slot.t s) _ _ _ q82 q83) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q26 _ _ _ (@Tropic.Lin.radd q4 q26 _ _ (@Tropic.spot_intro q4 q26 14 _ 19 rfl rfl) _ _
                                                          (Tropic.spot_intro q4 q26 2 (Slot.t S) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 1 (Slot.t s) 19 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q84 :);
                                                          (Tropic.Lin.finish q4 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q26 1 (Slot.t s) 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) q85 0 (@Tropic.checked q4 q26 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q10 _)
                                                          (@t_pos s)) :)
                                                        have q90 := fun (q88 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q10 (Slot.t s)) (t_pos s)
                                                          (Tropic.Step.of_zero q4 (Slot.t s) true q88)
                                                        have q91 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q26 1 (Slot.t s) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q26 2 (Slot.t S) 19 rfl rfl) (Classical.byContradiction q87) q90
                                                          (Tropic.Mag.twoMark q4 (Scale.v g))
                                                        have q93 := fun (q1 : ¬Mod g s) => have q75 := (fun (q2 : Tropic.Cmp q4 (Scale.v g) (Slot.t s) q5) => have q73 := (@And.intro (Scale.Mod g q23) (Scale.Mod g (Slot.t s))
                                                          (Classical.byContradiction q72) q2 :); have q74 := (@And.intro (Scale.Mod g (a s)) _ (Classical.byContradiction q53) q73 :); (q1 q74 :) :);
                                                          have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q75 q16 _ (Tropic.Mag.plus _ _ _ _ q79 _ q91)
                                                          (@Tropic.checked q4 q26 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :)
                                                        exact Classical.byContradiction q93)

omit h

theorem refl (s : Slot) : s.Carve s := ⟨le_rfl,le_rfl,rfl⟩

theorem trim (s : Slot) (l r : ℝˢ) : (s.trim l r).Carve s :=
  have h := HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  ⟨h.1,h.2,s.trim_t l r⟩

end Slot.Carve

namespace Slot

variable {s m l r : Slot}

theorem Carve.then_sub (h : l.Carve m) (k : m.Carve s) : l.Carve s :=
  ⟨k.1.trans h.1,h.2.1.trans k.2.1,h.t.trans k.t⟩

theorem Carve.trim_eq_self (h : l.Carve s) : s.trim l.a l.b = l :=
  (s.trim _ _).ext (HB.ext (h.cell.trim l.lt).1 (h.cell.trim l.lt).2)
    ((s.trim_t ..).trans h.t.symm)

/-- Two-way radial partition. -/
def SplitCell (m l r : Slot) :=
  l.a = m.a ∧ l.b = r.a ∧ r.b = m.b ∧ l.t = m.t ∧ r.t = m.t

theorem SplitCell.left (p : m.SplitCell l r) : l.Carve m :=
  ⟨p.1.ge,by rw [p.2.1, ←p.2.2.1]; exact r.lt.le,p.2.2.2.1⟩

theorem SplitCell.right (p : m.SplitCell l r) : r.Carve m :=
  ⟨by rw [←p.1,←p.2.1]; exact l.lt.le,p.2.2.1.le,p.2.2.2.2⟩

theorem SplitCell.mu (p : m.SplitCell l r) : l.mu + r.mu = m.mu := by
  rw [←p.left.muOn,←p.right.muOn,p.2.1,p.1,p.2.2.1,muOn_add,muOn_full]

theorem SplitCell.nu (p : m.SplitCell l r) : l.nu + r.nu = m.nu := by
  rw [←p.left.nuOn,←p.right.nuOn,p.2.1,p.1,p.2.2.1,nuOn_add,nuOn_full]

end Slot

variable {G : Scale}

set_option maxHeartbeats 4000000 in
/-- Superadditive deficit with quadratic lower estimate is nonnegative. -/
theorem tight_interval {a b : ℝˢ} (ha : G.Mod a) (hb : G.Mod b) (hab : a < b)
    (f : ℝˢ → ℝˢ → G.R) (C : G.R)
    (add : ∀ x y, a < x → x < y → y ≤ b → f a x + f x y ≤ f a y)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b → -(f x y) ≤ C * G.res ((y-x)^2))
    (legal_start : Legal (f a)) :
    0 ≤ f a b := by
  let u (x y : ℝˢ) := if x < y then -(f x y) else 0
  have e := telescope_quadratic (lf := by exact fun I => plot_fun fun J r x a_1 => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                            (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) a_1)) (Plot.app (Scale.legal_neg J) (Plot.app (legal_start J) a_1)) (legal_auto 0 J))
    (f := u) le_rfl hab.le (by 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := b - a
                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                            let q6 := Tropic.Step.one q5
                                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                            let q10 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => a) fun h => b) }
                                                            have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 a 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 b 7 rfl rfl)
                                                              (Tropic.Op.subRow q5 b a)
                                                            have q12 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                            have q16 := fun (q14 : Tropic.Good q5 false false q2) => have q15 := (@Iff.mpr _ (Tropic.Good q5 true true q2) (Tropic.Op.leSub q5 b a) (Tropic.Step.of_zero q5 q2 true q14) :);
                                                              (Iff.mp (Tropic.Op.ltNot q5 a b) hab q15 :)
                                                            let q17 := Tropic.Step.two q5
                                                            have q28 := fun (q26 : Tropic.Good q5 true true q2) => Iff.mp (Tropic.Op.ltNot q5 a b) hab (@Iff.mpr _ _ (Tropic.Op.leSub q5 b a) q26)
                                                            have q34 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                            have q36 := fun (q1 : ¬Scale.Mod G q2) => have q22 := (fun (q13 : Tropic.Promo q5 true q2 b) => have q18 := (Tropic.Step.cmp_link _ q17 _ _
                                                              (Tropic.Step.promo_cmp _ _ _ _ q13) q16 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 3 b 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) hb q18
                                                              (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q20 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q10 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 b 7 rfl rfl)
                                                              (Tropic.Step.promo_cmp _ _ _ _ q13) q16 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _
                                                              (Tropic.spot_intro q5 q10 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) (@Tropic.checked q5 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q21 :) :);
                                                              have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 3 b 7 rfl rfl) q22 :); have q30 := (fun (q9 : ¬Tropic.Promo q5 false q2 a) =>
                                                              have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 2 a 7 rfl rfl) q9 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 7 3))) q23 (Tropic.Pack.spot (Nat.pow 7 2)) q24 :); (Tropic.Lin.finish q5 q10 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 7 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q25) 0
                                                              (@Tropic.checked q5 q10 _ 7 rfl rfl) q28 :) :); have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                                              (Tropic.spot_intro q5 q10 2 a 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) ha (Tropic.Step.cmp_link _ q17 _ _ q31 q16) (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                                              have q33 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q10 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 a 7 rfl rfl) q31 q16 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                              have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q2 7 rfl rfl) q1 q8 _
                                                              (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                            exact Classical.byContradiction q36))
    C.val (by (set_option backward.isDefEq.respectTransparency false in
               have q2 := fun (q1 : ¬Scale.Mod G (Scale.R.val C)) => q1 (@Scale.R.mod G C)
               exact Classical.byContradiction q2))
    (fun x y i j k => by
      unfold u
      rcases i.eq_or_lt with rfl | i'
      · rw [if_neg (lt_irrefl a)]
        (set_option backward.isDefEq.respectTransparency false in
         let q2 := Scale.R.val (if a < y then -f a y else 0)
         let q3 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := q2 - q3
         let q7 := max q6 0
         let q8 := Tropic.Step.zero q5
         let q9 := Tropic.Op.sub q5 q7 q8
         let q10 := Tropic.Op.sub q5 q7 q6
         let q11 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q2) fun h => q3) (Tropic.fork q5 5
           (fun h => q6) fun h => q10)) }
         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 17 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
         have q13 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q12)
         have q14 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) rfl
         let q17 := Tropic.Step.one q5
         have q21 := fun (q19 : Tropic.Good q5 false false q17) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) q2 _ (@Tropic.spot_intro q5 q11 3 q2 17 rfl rfl) q3 _
           (@Tropic.spot_intro q5 q11 4 q3 17 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q6 _ (@Tropic.spot_intro q5 q11 5 q6 17 rfl rfl) q3 _ (@Tropic.spot_intro q5 q11 4 q3 17 rfl rfl) q2 _
           (@Tropic.spot_intro q5 q11 3 q2 17 rfl rfl) (@Tropic.Op.subRow q5 q2 q3)))
         have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 17 rfl rfl) q6 _ (@Tropic.spot_intro q5 q11 5 q6 17 rfl rfl) q7 _
           (Tropic.spot_intro q5 q11 2 q7 17 rfl rfl) (@Tropic.Op.subRow q5 q7 q6)) _ (Tropic.Lin.rzNeg _ _ _ q12))
         have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
         have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) q26
         have q28 := Tropic.Lin.times q5 q11 true q9 (Tropic.Pack.spot (Nat.pow 17 1)) q27 2
         have q39 := fun (q23 : ¬Tropic.Good q5 false false q9) => have q30 := (fun (q29 : ¬Tropic.Good q5 false false q10) => q23 (Tropic.Op.maxComp q5 q6 q8 q29) :); have q31 := (Tropic.Step.of_zero _ _ true
           (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.ofGood q5 q11 true q9 true q10 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q5 q11 6 q10 17 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus q5 q11 true q9
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q25) _ q33 :); have q37 := (fun
           (q35 : Tropic.Good q5 true true q9) => have q36 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q35 :); (q23 q36 :) :);
           (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q5 q11 0 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
              (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 17 2))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q34 0 (@Tropic.checked q5 q11 _ 17 rfl rfl) q37 :)
         have q45 := fun (q1 : ¬AlmostLE (Scale.v G) q2 q3) => have q18 := (fun (q16 : ¬Tropic.Cmp q5 (Scale.v G) q17 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q18) q21 :); have q41 := (fun (q15 : Tropic.Cmp q5 (Tropic.Step.two q5) q7 q9) => Tropic.Step.cmp_link _ _ _ _ q15 q22 (Classical.byContradiction q39) :);
           have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 0 q9 17 rfl rfl) q41 :); have q43 := (@Tropic.Lin.plus.{0} q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 17 1)) q14 (Tropic.Pack.spot
           (Nat.pow 17 0)) q42 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q43) 0 (@Tropic.checked q5 q11 _ 17 rfl rfl) q22 :)
         exact Classical.byContradiction q45)
      rcases j.eq_or_lt with rfl | j'
      · rw [if_neg (lt_irrefl x)]
        (set_option backward.isDefEq.respectTransparency false in
         let q2 := Scale.R.val (if a < x then -f a x else 0)
         let q3 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := q2 - q3
         let q7 := max q6 0
         let q8 := Tropic.Step.zero q5
         let q9 := Tropic.Op.sub q5 q7 q8
         let q10 := Tropic.Op.sub q5 q7 q6
         let q11 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q2) fun h => q3) (Tropic.fork q5 5
           (fun h => q6) fun h => q10)) }
         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 17 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
         have q13 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q12)
         have q14 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) rfl
         let q17 := Tropic.Step.one q5
         have q21 := fun (q19 : Tropic.Good q5 false false q17) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q2 _ (@Tropic.spot_intro q5 q11 3 q2 17 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) q3 _
           (@Tropic.spot_intro q5 q11 4 q3 17 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q6 _ (@Tropic.spot_intro q5 q11 5 q6 17 rfl rfl) q3 _ (@Tropic.spot_intro q5 q11 4 q3 17 rfl rfl) q2 _
           (@Tropic.spot_intro q5 q11 3 q2 17 rfl rfl) (@Tropic.Op.subRow q5 q2 q3)))
         have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 17 rfl rfl) q6 _ (@Tropic.spot_intro q5 q11 5 q6 17 rfl rfl) q7 _
           (Tropic.spot_intro q5 q11 2 q7 17 rfl rfl) (@Tropic.Op.subRow q5 q7 q6)) _ (Tropic.Lin.rzNeg _ _ _ q12))
         have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
         have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q11 1 q8 17 rfl rfl) q26
         have q28 := Tropic.Lin.times q5 q11 true q9 (Tropic.Pack.spot (Nat.pow 17 1)) q27 2
         have q39 := fun (q23 : ¬Tropic.Good q5 false false q9) => have q30 := (fun (q29 : ¬Tropic.Good q5 false false q10) => q23 (Tropic.Op.maxComp q5 q6 q8 q29) :); have q31 := (Tropic.Step.of_zero _ _ true
           (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.ofGood q5 q11 true q9 true q10 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q5 q11 6 q10 17 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus q5 q11 true q9
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q25) _ q33 :); have q37 := (fun
           (q35 : Tropic.Good q5 true true q9) => have q36 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q35 :); (q23 q36 :) :);
           (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q5 q11 0 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
              (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 17 2))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q34 0 (@Tropic.checked q5 q11 _ 17 rfl rfl) q37 :)
         have q45 := fun (q1 : ¬AlmostLE (Scale.v G) q2 q3) => have q18 := (fun (q16 : ¬Tropic.Cmp q5 (Scale.v G) q17 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q18) q21 :); have q41 := (fun (q15 : Tropic.Cmp q5 (Tropic.Step.two q5) q7 q9) => Tropic.Step.cmp_link _ _ _ _ q15 q22 (Classical.byContradiction q39) :);
           have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 0 q9 17 rfl rfl) q41 :); have q43 := (@Tropic.Lin.plus.{0} q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 17 1)) q14 (Tropic.Pack.spot
           (Nat.pow 17 0)) q42 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q43) 0 (@Tropic.checked q5 q11 _ 17 rfl rfl) q22 :)
         exact Classical.byContradiction q45)
      rw [if_pos (i'.trans j'),if_pos i',if_pos j']
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
       let q4 := Scale.R.val (-f a y) - (Scale.R.val (-f a x) + Scale.R.val (-f x y))
       let q5 := max q4 0
       let q6 := Tropic.Op.sub q3 q5 (Tropic.Step.zero q3)
       let q7 : (Tropic.Basis q3) := { base := 33, env := Tropic.fork q3 6 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => -Scale.R.val (f a y)) (Tropic.fork q3 1 (fun h => Scale.R.val (f a y)) fun h => Tropic.Step.zero q3)) (Tropic.fork q3 4
                                         (Tropic.fork q3 3 (fun h => -Scale.R.val (f a x)) fun h => Scale.R.val (f a x)) (Tropic.fork q3 5 (fun h => -Scale.R.val (f x y)) fun h => Scale.R.val (f x y)))) (Tropic.fork q3 9 (Tropic.fork q3 7
         (fun h => Scale.R.val (-f a x) + Scale.R.val (-f x y)) (Tropic.fork q3 8 (fun h => q4) fun h => Tropic.Op.sub q3 q5 q4)) (Tropic.fork q3 11 (Tropic.fork q3 10 (fun h => q5) fun h => q6) (Tropic.fork q3 12 (fun h => Scale.R.val
         (f a x) + Scale.R.val (f x y)) fun h => Tropic.Op.sub q3 (Scale.R.val (f a x) + Scale.R.val (f x y)) (Scale.R.val (f a y))))) }
       have q8 := Tropic.spot_intro q3 q7 0 (-Scale.R.val (f a y)) 33 rfl rfl
       have q9 := Tropic.spot_intro q3 q7 1 (Scale.R.val (f a y)) 33 rfl rfl
       have q10 := Tropic.spot_intro q3 q7 2 (Tropic.Step.zero q3) 33 rfl rfl
       have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.negRow q3 (Scale.R.val (f a y)))
       have q12 := Tropic.spot_intro q3 q7 3 (-Scale.R.val (f a x)) 33 rfl rfl
       have q13 := Tropic.spot_intro q3 q7 4 (Scale.R.val (f a x)) 33 rfl rfl
       have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q10 (Tropic.Op.negRow q3 (Scale.R.val (f a x)))
       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q14
       have q16 := Tropic.spot_intro q3 q7 5 (-Scale.R.val (f x y)) 33 rfl rfl
       have q17 := Tropic.spot_intro q3 q7 6 (Scale.R.val (f x y)) 33 rfl rfl
       have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q10 (Tropic.Op.negRow q3 (Scale.R.val (f x y)))
       have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ q12 _ _ q16 _ _ (@Tropic.spot_intro q3 q7 7 _ 33 rfl rfl) rfl))
       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q4 _ (@Tropic.spot_intro q3 q7 8 q4 33 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 7 _ 33 rfl rfl) _ _ q8 (@Tropic.Op.subRow q3 _ _))) _
         (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 9 _ 33 rfl rfl) q4 _ (@Tropic.spot_intro q3 q7 8 q4 33 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 10 q5 33 rfl rfl) (@Tropic.Op.subRow q3 q5 q4))
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ q13 _ _ q17 _ _ (@Tropic.spot_intro q3 q7 12 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd q3 q7 _ _
         (@Tropic.spot_intro q3 q7 13 _ 33 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q3 q7 12 _ 33 rfl rfl) (@Tropic.Op.subRow q3 _ _))
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 11 q6 33 rfl rfl) _ _ q10 q5 _ (@Tropic.spot_intro q3 q7 10 q5 33 rfl rfl) (@Tropic.Op.subRow q3 q5 _))) _ q21
       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
       have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
       have q25 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q24) 2
       have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q23) _ q25
       have q29 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 11 q6 33 rfl rfl) _ _ q10 q5 _ (Tropic.spot_intro q3 q7 10 q5 33 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
       let q33 := Tropic.Step.one q3
       have q37 := fun (q35 : Tropic.Good q3 false false q33) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q35)
       have q46 := Tropic.Op.leSub q3 (Scale.R.val (f a x) + Scale.R.val (f x y)) (Scale.R.val (f a y))
       have q47 := Iff.mp (@RTrop.le G (f a x + f x y) (f a y)) (add _ _ i' j' k)
       have q48 := @Iff.mp (Scale.R.val (f a x + f x y) ≤ Scale.R.val (f a y)) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val (f a x) + Scale.R.val (f x y)) (Scale.R.val (f a y)))) q46 q47
       have q49 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q3 q7 13 _ 33 rfl rfl) q48
       have q56 := fun (q1 : ¬AlmostLE (Scale.v G) (Scale.R.val (-f a y)) (Scale.R.val (-f a x) + Scale.R.val (-f x y))) => have q34 := (fun (q32 : ¬Tropic.Cmp q3 (Scale.v G) q33 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :);
         have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37 :); have q40 := (fun (q28 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q6) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q3 q7 11 q6 33 rfl rfl) q28 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 33 11)) q30 :);
         (Tropic.Lin.finish q3 q7 false q5 false (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro q3 q7 10 q5 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
         (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q31) 0
         (@Tropic.checked q3 q7 _ 33 rfl rfl) q38 :) :); have q43 := (fun (q27 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => have q41 := (Tropic.Op.maxComp q3 q4 (Tropic.Step.zero q3) q27 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q40) q38 q41 :) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q3 q7 9 _ 33 rfl rfl) q44 :);
         have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q49 :); have q54 := (fun (q51 : Tropic.Good q3 true true q6) =>
         have q52 := (Tropic.Step.sign_zero _ q6 (Tropic.Op.maxY q3 q4 (Tropic.Step.zero q3)) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 q52 :) :);
         (Tropic.Lin.finish q3 q7 true q6 true (Tropic.Pack.spot (Nat.pow 33 11)) (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 33 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 33 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13))
            (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q50) 0 (@Tropic.checked q3 q7 _ 33 rfl rfl) q54 :)
       exact Classical.byContradiction q56))
    (fun x y i j k => by
      unfold u
      rcases j.eq_or_lt with rfl | j'
      · rw [if_neg (lt_irrefl _),sub_self]
        (set_option backward.isDefEq.respectTransparency false in
         let q2 := Scale.R.val C * 0 ^ 2
         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
         let q5 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2
         let q6 := max q5 0
         let q7 := Tropic.Step.zero q4
         let q8 := Tropic.Op.sub q4 q6 q7
         let q9 := Tropic.Op.sub q4 q6 q5
         let q10 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q7) fun h => q6)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => q2) fun h => q9)) }
         have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 13 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
         have q12 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q11)
         have q13 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q10 1 q7 13 rfl rfl) rfl
         let q16 := Tropic.Step.one q4
         have q20 := fun (q18 : Tropic.Good q4 false false q16) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q18)
         have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q5 _ (@Tropic.spot_intro q4 q10 3 q5 13 rfl rfl) q2 _ (@Tropic.spot_intro q4 q10 4 q2 13 rfl rfl) q7 _
           (Tropic.spot_intro q4 q10 1 q7 13 rfl rfl) (@Tropic.Op.subRow q4 q7 q2))) _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 q9 _ (@Tropic.spot_intro q4 q10 5 q9 13 rfl rfl) q5 _
           (@Tropic.spot_intro q4 q10 3 q5 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 2 q6 13 rfl rfl) (@Tropic.Op.subRow q4 q6 q5)) _ (Tropic.Lin.rzNeg _ _ _ q11))
         have q24 := Tropic.Step.prod_right q4 (Scale.R.val C) (0 ^ 2) q2 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q7 _ 1 rfl) rfl)
         have q25 := Tropic.Lin.ofGood q4 q10 true q8 false q2 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q10 4 q2 13 rfl rfl) (Tropic.Step.of_zero q4 q2 false q24)
         have q36 := fun (q22 : ¬Tropic.Good q4 false false q8) => have q27 := (fun (q26 : ¬Tropic.Good q4 false false q9) => q22 (Tropic.Op.maxComp q4 q5 q7 q26) :); have q28 := (Tropic.Step.of_zero _ _ true
           (Classical.byContradiction q27) :); have q29 := (Tropic.Lin.ofGood q4 q10 true q8 true q9 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q4 q10 5 q9 13 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
           (Nat.pow 13 4)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q30 :); have q34 := (fun (q32 : Tropic.Good q4 true true q8) =>
           have q33 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q32 :); (q22 q33 :) :);
           (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q10 0 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
              (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q31 0 (@Tropic.checked q4 q10 _ 13 rfl rfl) q34 :)
         have q42 := fun (q1 : @Not (@AlmostLE (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) (@Scale.R.val G 0) q2)) => have q17 := (fun (q15 : ¬Tropic.Cmp q4 (Scale.v G) q16 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :);
           have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q20 :); have q38 := (fun (q14 : Tropic.Cmp q4 (Tropic.Step.two q4) q6 q8) => Tropic.Step.cmp_link _ _ _ _ q14 q21 (Classical.byContradiction q36) :);
           have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 0 q8 13 rfl rfl) q38 :); have q40 := (@Tropic.Lin.plus.{0} q4 q10 false q6 (Tropic.Pack.spot (Nat.pow 13 1)) q13 (Tropic.Pack.spot
           (Nat.pow 13 0)) q39 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q40) 0 (@Tropic.checked q4 q10 _ 13 rfl rfl) q21 :)
         exact Classical.byContradiction q42)
      rw [if_pos j']
      rw [← Scale.res_le_iff (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := fun (q1 : ¬Scale.Mod G (Scale.R.val (-f x y))) => q1 (@Scale.R.mod G (-f x y))
                                  exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := y - x
                                                                            let q3 := q2 ^ 2
                                                                            let q4 := Scale.R.val C * q3
                                                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                            let q9 := Tropic.Step.one q7
                                                                            let q12 := Tropic.Op.sub q7 a x
                                                                            let q13 := Tropic.Op.sub q7 y b
                                                                            let q14 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => q2)
                                                                                                               (Tropic.fork q7 3 (fun h => q3) fun h => Scale.R.val C))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => b) (Tropic.fork q7 6
                                                                              (fun h => x) fun h => y)) (Tropic.fork q7 8 (fun h => q12) (Tropic.fork q7 9 (fun h => a) fun h => q13))) }
                                                                            have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q14 0 q9 21 rfl rfl)
                                                                            have q16 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q15)
                                                                            have q19 := fun (q17 : Tropic.Good q7 false false q2) => have q18 := (@Iff.mpr _ (Tropic.Good q7 true true q2) (Tropic.Op.leSub q7 y x)
                                                                              (Tropic.Step.of_zero q7 q2 true q17) :); (Iff.mp (Tropic.Op.ltNot q7 x y) j' q18 :)
                                                                            have q20 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q14 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 q3 21 rfl rfl) _ (@Eq.refl (NSA.Obj.El
                                                                              (fixed ℝ)) q3) q19
                                                                            have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 q2 _ (Tropic.spot_intro q7 q14 2 q2 21 rfl rfl) x _
                                                                              (@Tropic.spot_intro q7 q14 6 x 21 rfl rfl) y _ (@Tropic.spot_intro q7 q14 7 y 21 rfl rfl) (@Tropic.Op.subRow q7 y x))) _ (@Tropic.Lin.rzPlus q7 q14 _
                                                                              (@Tropic.Lin.radd q7 q14 q12 _ (@Tropic.spot_intro q7 q14 8 q12 21 rfl rfl) x _ (@Tropic.spot_intro q7 q14 6 x 21 rfl rfl) a _
                                                                              (@Tropic.spot_intro q7 q14 9 a 21 rfl rfl) (@Tropic.Op.subRow q7 a x)) _ (@Tropic.Lin.radd q7 q14 q13 _ (@Tropic.spot_intro q7 q14 10 q13 21 rfl rfl) b _
                                                                              (Tropic.spot_intro q7 q14 5 b 21 rfl rfl) y _ (@Tropic.spot_intro q7 q14 7 y 21 rfl rfl) (@Tropic.Op.subRow q7 y b)))
                                                                            have q28 := Tropic.spot_intro q7 q14 4 (Scale.R.val C) 21 rfl rfl
                                                                            have q37 := @Iff.mp _ (Tropic.Good q7 true true q12) (Tropic.Op.leSub q7 a x) i
                                                                            have q38 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q7 q14 8 q12 21 rfl rfl) q37
                                                                            have q39 := @Iff.mp _ (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 y b) k
                                                                            have q40 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q7 q14 10 q13 21 rfl rfl) q39
                                                                            have q41 := Tropic.Lin.plus q7 q14 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q40
                                                                            have q45 := fun (q43 : Tropic.Good q7 true true q2) => Iff.mp (Tropic.Op.ltNot q7 x y) j' (@Iff.mpr _ _ (Tropic.Op.leSub q7 y x) q43)
                                                                            have q53 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 21 2)))) 2))))) 21 rfl rfl
                                                                            have q55 := fun (q1 : ¬Scale.Mod G q4) => have q10 := (fun (q5 : Tropic.Good q7 false false (Scale.R.val C)) => have q8 := (Tropic.Step.prod_left q7
                                                                              (Scale.R.val C) q3 q4 rfl q5 :); (Tropic.Step.cmp_z q7 (Scale.v G) q4 q9 q1 q8 :) :); have q11 := (Tropic.Step.cmp_link q7 (Scale.v G) (Scale.R.val C) q9
                                                                              (@Scale.R.mod G C) q10 :); have q21 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q20) _ (@Tropic.Mag.ofUnit q7 q14 _ _
                                                                              (@Tropic.Mag.ofMul q7 q14 _ _ (@Tropic.spot_intro q7 q14 4 _ 21 rfl rfl) q3 _ (Tropic.spot_intro q7 q14 3 q3 21 rfl rfl) q4 _
                                                                              (@Tropic.spot_intro q7 q14 1 q4 21 rfl rfl) rfl (@Tropic.Step.cmp_z q7 _ q4 q9 q1))) :); have q22 := (Tropic.Mag.plus _ _ _ _
                                                                              (Tropic.Mag.times _ _ _ _ q16 2) _ q21 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q7 q14 0 q9 21 rfl rfl) (@Scale.R.mod G C) q10
                                                                              (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q33 := (fun (q25 : Tropic.Promo q7 false q2 a) => have q26 := (Tropic.Step.cmp_link _ (Tropic.Step.two q7) _ _
                                                                              (Tropic.Step.promo_cmp _ _ _ _ q25) q19 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 9 a 21 rfl rfl) _ _
                                                                              (Tropic.spot_intro q7 q14 0 q9 21 rfl rfl) ha q26 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _
                                                                              (@Tropic.Mag.times q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ _ q2 _ (Tropic.spot_intro q7 q14 2 q2 21 rfl rfl) a _ (Tropic.spot_intro q7 q14 9 a 21 rfl rfl)
                                                                              (Tropic.Step.promo_cmp _ _ _ _ q25) q19 (@Tropic.Mag.twoMark q7 _)) 2) :); have q31 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q27 2) _ q30 :);
                                                                              have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q4 21 rfl rfl) q1 q11 _
                                                                              (Tropic.Mag.plus _ _ _ _ q22 _ q31) (@Tropic.checked q7 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :);
                                                                              have q34 := (Tropic.Lin.ofNotPromo q7 q14 q2 false a (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q7 q14 9 a 21 rfl rfl) q33 :);
                                                                              have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q24) (Tropic.Pack.spot (Nat.pow 21 9)) q34 :); have q47 := (fun
                                                                              (q23 : ¬Tropic.Promo q7 true q2 b) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 5 b 21 rfl rfl) q23 :);
                                                                              have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q36 _ q41 :); (Tropic.Lin.finish q7 q14 true q2 true (Tropic.Pack.spot
                                                                              (Nat.pow 21 2)) (Tropic.spot_intro q7 q14 2 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))
                                                                              (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q42) 0 (@Tropic.checked q7 q14 _ 21 rfl rfl) q45 :) :);
                                                                              have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _ (Tropic.Step.two q7) _ _ q48 q19 :);
                                                                              have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 5 b 21 rfl rfl) _ _ (Tropic.spot_intro q7 q14 0 q9 21 rfl rfl) hb q49 (Tropic.Mag.rootMark q7
                                                                              (Scale.v G)) :); have q51 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.times q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ _ q2 _
                                                                              (Tropic.spot_intro q7 q14 2 q2 21 rfl rfl) b _ (Tropic.spot_intro q7 q14 5 b 21 rfl rfl) q48 q19 (@Tropic.Mag.twoMark q7 _)) 2) :);
                                                                              have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ q51 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                              (Tropic.spot_intro q7 q14 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q4 21 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q52) q53 :);
                                                                              (Tropic.Mag.finish _ _ q54 :)
                                                                            exact Classical.byContradiction q55)),Scale.res_mul (by 
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := fun (q1 : ¬Scale.Mod G (Scale.R.val C)) => q1 (@Scale.R.mod G C)
                                                                    exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              let q2 := y - x
                                                                                                              let q3 := q2 ^ 2
                                                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                              let q7 := Tropic.Step.one q6
                                                                                                              have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                                                              let q10 := Tropic.Op.sub q6 a x
                                                                                                              let q11 := Tropic.Op.sub q6 y b
                                                                                                              let q12 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h =>
                                                                                                                                                 q3) (Tropic.fork q6 2 (fun h => q2) fun h => b)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h =>
                                                                                                                x) fun h => y) (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => a) fun h => q11))) }
                                                                                                              have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl)
                                                                                                              have q14 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q13)
                                                                                                              have q17 := fun (q15 : Tropic.Good q6 false false q2) => have q16 := (@Iff.mpr _ (Tropic.Good q6 true true q2)
                                                                                                                (Tropic.Op.leSub q6 y x) (Tropic.Step.of_zero q6 q2 true q15) :); (Iff.mp (Tropic.Op.ltNot q6 x y) j' q16 :)
                                                                                                              have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q12 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) _
                                                                                                                (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q17
                                                                                                              have q19 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q18
                                                                                                              have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q2 _
                                                                                                                (Tropic.spot_intro q6 q12 2 q2 15 rfl rfl) x _ (@Tropic.spot_intro q6 q12 4 x 15 rfl rfl) y _
                                                                                                                (@Tropic.spot_intro q6 q12 5 y 15 rfl rfl) (@Tropic.Op.subRow q6 y x))) _ (@Tropic.Lin.rzPlus q6 q12 _
                                                                                                                (@Tropic.Lin.radd q6 q12 q10 _ (@Tropic.spot_intro q6 q12 6 q10 15 rfl rfl) x _ (@Tropic.spot_intro q6 q12 4 x 15 rfl rfl) a _
                                                                                                                (@Tropic.spot_intro q6 q12 7 a 15 rfl rfl) (@Tropic.Op.subRow q6 a x)) _ (@Tropic.Lin.radd q6 q12 q11 _
                                                                                                                (@Tropic.spot_intro q6 q12 8 q11 15 rfl rfl) b _ (Tropic.spot_intro q6 q12 3 b 15 rfl rfl) y _
                                                                                                                (@Tropic.spot_intro q6 q12 5 y 15 rfl rfl) (@Tropic.Op.subRow q6 y b)))
                                                                                                              have q32 := @Iff.mp _ (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 a x) i
                                                                                                              have q33 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q12 6 q10 15 rfl rfl) q32
                                                                                                              have q34 := @Iff.mp _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 y b) k
                                                                                                              have q35 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q12 8 q11 15 rfl rfl) q34
                                                                                                              have q36 := Tropic.Lin.plus q6 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q33 (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 8))) q35
                                                                                                              have q40 := fun (q38 : Tropic.Good q6 true true q2) => Iff.mp (Tropic.Op.ltNot q6 x y) j' (@Iff.mpr _ _
                                                                                                                (Tropic.Op.leSub q6 y x) q38)
                                                                                                              have q48 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 2)))) 2)))) 15 rfl rfl
                                                                                                              have q50 := fun (q1 : ¬Scale.Mod G q3) => have q28 := (fun (q22 : Tropic.Promo q6 false q2 a) =>
                                                                                                                have q23 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) q17 :);
                                                                                                                have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 7 a 15 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) ha q23 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q25 := (Tropic.Mag.plus _ _ _ _
                                                                                                                (Tropic.Mag.times _ _ _ _ q24 2) _ (@Tropic.Mag.times q6 q12 _ _ (@Tropic.Mag.weak q6 q12 _ _ q2 _
                                                                                                                (Tropic.spot_intro q6 q12 2 q2 15 rfl rfl) a _ (Tropic.spot_intro q6 q12 7 a 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22) q17
                                                                                                                (@Tropic.Mag.twoMark q6 _)) 2) :); have q26 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q19) _ q25 :);
                                                                                                                have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) q1 q9 _ q26 (@Tropic.checked q6 q12 _ 15 rfl rfl) :);
                                                                                                                (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.ofNotPromo q6 q12 q2 false a (Tropic.Pack.spot (Nat.pow 15 7))
                                                                                                                (Tropic.spot_intro q6 q12 7 a 15 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q21)
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 7)) q29 :); have q42 := (fun (q20 : ¬Tropic.Promo q6 true q2 b) =>
                                                                                                                have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 b 15 rfl rfl) q20 :);
                                                                                                                have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q31 _ q36 :);
                                                                                                                (Tropic.Lin.finish q6 q12 true q2 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q12 2 q2 15 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q37) 0
                                                                                                                (@Tropic.checked q6 q12 _ 15 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42) :);
                                                                                                                have q44 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ q43 q17 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q6 q12 3 b 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) hb q44 (Tropic.Mag.rootMark q6
                                                                                                                (Scale.v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 2) _ (@Tropic.Mag.times q6 q12 _ _
                                                                                                                (@Tropic.Mag.weak q6 q12 _ _ q2 _ (Tropic.spot_intro q6 q12 2 q2 15 rfl rfl) b _
                                                                                                                (Tropic.spot_intro q6 q12 3 b 15 rfl rfl) q43 q17 (@Tropic.Mag.twoMark q6 _)) 2) :); have q47 := (Tropic.Mag.plus _ _ _ _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q14 _ q19) _ q46 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q6 q12 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) q1 q9 _ q47 q48 :);
                                                                                                                (Tropic.Mag.finish _ _ q49 :)
                                                                                                              exact Classical.byContradiction q50)),Scale.res_val,Scale.res_val]
      exact step x y i j' k)
  unfold u at e
  rw [if_pos hab] at e
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (f a b)
   let q6 := Scale.R.val (-f a b) - 0
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q4
   let q9 := Tropic.Step.one q4
   let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
   let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q9) (Tropic.fork q4 2 (fun h => q10) fun h => q5)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => -q5)
     fun h => q8) (Tropic.fork q4 6 (fun h => q6) fun h => Tropic.Op.sub q4 q7 q6)) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (-q5) 13 rfl rfl) (Tropic.Op.subRow q4 (-q5) q8)
   have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 7 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 6 q6 13 rfl rfl) q7 _ (@Tropic.spot_intro q4 q11 0 q7 13 rfl rfl) (@Tropic.Op.subRow q4 q7 q6))
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 3 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) (@Tropic.Op.negRow q4 q5)) _
     (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q16 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q11 7 _ 13 rfl rfl) (Tropic.Op.maxX q4 q6 q8)
   let q27 := Tropic.Step.two q4
   have q29 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
   have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q7) (@Iff.refl _) e
   have q41 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 2 q10 13 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 3 q5 13 rfl rfl) q8 _
     (Tropic.spot_intro q4 q11 5 q8 13 rfl rfl) (@Tropic.Op.subRow q4 q8 q5)))
   have q42 := Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q4 q11 5 q8 13 rfl rfl) rfl
   have q50 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q52 := fun (q1 : ¬0 ≤ f a b) => have q20 := (fun (q19 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q19) :); have q22 := (fun (q2 : ¬Tropic.Promo q4 true q5 q7) =>
     have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 13 rfl rfl) q2 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q15 (Tropic.Pack.spot (Nat.pow 13 7)) q16 :);
     have q18 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q14) _ q17 :); (Tropic.Lin.finish q4 q11 true q5 false (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q4 _ 3 q5 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
     (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 7)))) q18 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q20 :) :);
     have q23 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22) :); have q26 := (fun (q24 : Tropic.Good q4 false false q5) => have q25 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (f a b))
     (Tropic.Step.of_zero q4 q5 false q24) :); (q1 q25 :) :); have q33 := (fun (q30 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5) => have q31 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q5) q30) :);
     have q32 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (f a b)) q31 :); (q1 q32 :) :); have q34 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (f a b)) (Iff.mpr q29 q33) :); have q36 := (fun (q28 : ¬Tropic.Cmp q4
     (Scale.v G) q9 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q10) (@Iff.refl _) q34 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 2 q10 13 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q39 := (Tropic.Mag.weak _ _ _ q27 _ _
     (Tropic.spot_intro q4 q11 3 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 13 rfl rfl) q23 q26 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
     (Tropic.Step.cmp_z _ _ _ _ q37) :); have q47 := (fun (q40 : ¬Tropic.Cmp q4 q27 q10 q5) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q5 13 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q42 (Tropic.Pack.spot (Nat.pow 13 3)) q43 :); (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q11 2 q10 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q45 :) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q10 13 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 3 q5 13 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q39 _ q48) :);
     have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) q37 (Tropic.Step.cmp_link _ q27 _ _ q23 q26) _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
   exact Classical.byContradiction q52)

namespace Slot

theorem split_trim (s : Slot) {x y w : ℝˢ} (h : s.a ≤ x) (i : x < y) (j : y < w) (k : w ≤ s.b) :
    (s.trim x w).SplitCell (s.trim x y) (s.trim y w) :=
  let u := Cell.trim ⟨h,i.le,j.le.trans k⟩ i
  let v := Cell.trim ⟨h.trans i.le,j.le,k⟩ j
  let p := Cell.trim ⟨h,(i.trans j).le,k⟩ (i.trans j)
  ⟨u.1.trans p.1.symm,u.2.trans v.1.symm,v.2.trans p.2.symm,
    by simp [trim_t],by simp [trim_t]⟩

private theorem quad {s m : Slot} (h : m.Carve s) :
    m.nu - m.mu / m.b ≤ (s.t / s.a^3) * (m.b - m.a)^2 := by
  have i := h.cell.mu_le
  rw [h.muOn] at i
  calc
    _ ≤ m.mu / m.a - m.mu / m.b := sub_le_sub_right m.nu_bounds.2 _
    _ = m.mu * (m.b-m.a) / (m.a*m.b) := by field_simp [m.a_pos.ne',m.b_pos.ne']
    _ ≤ (s.t/s.a * (m.b-m.a)) * (m.b-m.a) / (s.a*s.a) := by
      have d : 0 < m.b-m.a := by (set_option backward.isDefEq.respectTransparency false in
                                  let qq2 := b m - a m
                                  have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                  have qq7 := fun (qq5 : Tropic.Good qq4 true true qq2) => Iff.mp (Tropic.Op.ltNot qq4 (HB.a (I m)) (HB.b (I m))) (HB.lt (I m)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 _ _) qq5)
                                  have qq8 := @Iff.mpr (0 < qq2) (¬Tropic.Good qq4 true true qq2) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq2) qq7
                                  exact Classical.byContradiction (fun (qq1 : ¬0 < qq2) => qq1 qq8))
      have e : 0 < s.a := s.a_pos
      have f : 0 < s.t := s.t_pos
      gcongr <;> (first
                  | (set_option backward.isDefEq.respectTransparency false in
                     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                     have qq5 := Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) (HB.a (I m))
                     have qq7 := fun (qq2 : ¬Tropic.Good qq4 true false (HB.a (I m))) => @Iff.mp (0 < HB.a (I m)) (¬Tropic.Good qq4 true true (HB.a (I m))) qq5 (HB.a_pos (I m)) (Tropic.Step.sign_cover _ _ qq2)
                     have qq8 := fun (qq1 : ¬0 ≤ a m) => qq1 (Classical.byContradiction qq7)
                     exact Classical.byContradiction qq8)
                  | (set_option backward.isDefEq.respectTransparency false in
                     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     have qq3 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (HB.a (I s)) (HB.a (I m))
                     have qq4 := @Iff.mpr _ (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } true true
                       (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (HB.a (I s)) (HB.a (I m)))) qq3 (@Iff.mp _ _ qq3 (@And.left _ _ h))
                     exact Classical.byContradiction (fun (qq1 : ¬a s ≤ a m) => qq1 qq4))
                  | (set_option backward.isDefEq.respectTransparency false in
                     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                     let qq4 := Tropic.Op.sub qq3 (HB.a (I s)) (HB.b (I m))
                     let qq5 := Tropic.Op.sub qq3 (HB.a (I s)) (HB.a (I m))
                     let qq6 : (Tropic.Basis qq3) := { base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => HB.b (I m)) fun h => HB.a (I s))) (Tropic.fork qq3 3 (fun h => qq5)
                       (Tropic.fork qq3 4 (fun h => HB.a (I m)) fun h => b m - a m)) }
                     have qq7 := Tropic.spot_intro qq3 qq6 4 (HB.a (I m)) 13 rfl rfl
                     have qq8 := Tropic.spot_intro qq3 qq6 2 (HB.a (I s)) 13 rfl rfl
                     have qq9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq6 3 qq5 13 rfl rfl) _ _ qq7 _ _ qq8 (Tropic.Op.subRow qq3 (HB.a (I s)) (HB.a (I m)))
                     have qq10 := Tropic.spot_intro qq3 qq6 5 (b m - a m) 13 rfl rfl
                     have qq11 := Tropic.spot_intro qq3 qq6 1 (HB.b (I m)) 13 rfl rfl
                     have qq12 := Tropic.Lin.radd _ _ _ _ qq10 _ _ qq7 _ _ qq11 (Tropic.Op.subRow qq3 (HB.b (I m)) (HB.a (I m)))
                     have qq13 := Tropic.Lin.rzPlus _ _ _ qq9 _ (Tropic.Lin.rzNeg _ _ _ qq12)
                     have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq6 0 qq4 13 rfl rfl) _ _ qq11 _ _ qq8 (Tropic.Op.subRow qq3 (HB.a (I s)) (HB.b (I m)))
                     have qq15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq14) _ qq13
                     have qq16 := @Iff.mp _ (Tropic.Good qq3 true true qq5) (Tropic.Op.leSub qq3 (HB.a (I s)) (HB.a (I m))) (And.left h)
                     have qq17 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq3 qq6 3 qq5 13 rfl rfl) qq16
                     have qq20 := fun (qq18 : ¬Tropic.Good qq3 true false (b m - a m)) => Iff.mp (Tropic.Op.ltNot qq3 (HB.a (I m)) (HB.b (I m))) (HB.lt (I m)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 _ _) (@Tropic.Step.sign_cover qq3 _ qq18))
                     have qq21 := Tropic.Lin.ofGood qq3 qq6 true qq4 false (b m - a m) (Tropic.Pack.spot (Nat.pow 13 5)) qq10 (Classical.byContradiction qq20)
                     have qq22 := Tropic.Lin.plus qq3 qq6 true qq4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) qq17 (Tropic.Pack.spot (Nat.pow 13 5)) qq21
                     have qq23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq4 _ qq15) _ qq22
                     have qq28 := fun (qq1 : ¬a s ≤ b m) => have qq26 := (fun (qq24 : Tropic.Good qq3 true true qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 _ _) qq24) :);
                       (Tropic.Lin.finish qq3 qq6 true qq4 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                          (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) qq23 0
                          (@Tropic.checked qq3 qq6 _ 13 rfl rfl) qq26 :)
                     exact Classical.byContradiction qq28))
    _ = _ := by field_simp [s.a_pos.ne']

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tighten {s : Slot} (hs : s.Mod G)
    (f : Slot → G.R) {d : G.R} (hd : 0 ≤ d)
    (add : ∀ m l r, m.Carve s → m.SplitCell l r → f l + f r ≤ f m)
    (step : ∀ m, m.Carve s → d * G.res (m.mu / m.b) ≤ f m)
    (hf : Legal f) :
    d * G.res s.nu ≤ f s := by
  rw [← sub_nonneg,← (Carve.refl s).trim_eq_self]
  refine tight_interval (legal_start := by (set_option backward.isDefEq.respectTransparency false in
                                            let q5 := fixed ℝ
                                            let q9 := fun (ρ : PUnit.{1}) => Stamp
                                            have q10 := instAllLegalEl (fixed (Option ((_ : Sigma q9) × ℝ)))
                                            have q50 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q51 : Tropic.Kit := { K := NSA.Obj.El q5, field := instFieldHy, order := instLinearOrderHy, strict := q50 }
                                            let q52 := Tropic.Step.two q51
                                            let q56 := HB.a (I s)
                                            let q57 := Tropic.Step.zero q51
                                            let q58 := (a s)⁻¹
                                            have q62 := fun (q55 : Tropic.Good q51 false false q56) => have q59 := (Iff.mpr (Tropic.Step.inv_good q51 q56 q58 rfl false false) q55 :); have q60 := (Iff.mp
                                              (Tropic.Step.inv_good q51 q56 q58 rfl true true) (Tropic.Step.of_zero q51 q58 true q59) :);
                                              (@Iff.mp (0 < q56) (¬Tropic.Good q51 true true q56) (Tropic.Op.ltNot q51 q57 q56) (HB.a_pos (I s)) q60 :)
                                            let q63 := Tropic.Step.one q51
                                            have q64 := Tropic.Step.cmp_link q51 (Scale.v G) q56 q63 (@And.left _ _ hs) q62
                                            let q69 := fun (h : ℕ) => q63
                                            have q267 := fun (q164 : NSA.Obj.El q5) => have q167 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 5 q63 19 rfl rfl :); have q168 := (Tropic.Mag.negUnit _ _ _
                                              (Tropic.Mag.ofOne _ _ _ q167) :); have q169 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q168) 2 :); have q171 := (Tropic.Op.ltNot q51 q57 (HB.a (I (trim s (a s) q164))) :);
                                              have q173 := (fun (q170 : Tropic.Good q51 false false (a (trim s (a s) q164))⁻¹) => @Iff.mp (0 < HB.a (I (trim s (a s) q164))) (¬Tropic.Good q51 true true (HB.a (I (trim s (a s) q164)))) q171
                                              (HB.a_pos (I (trim s (a s) q164))) (@Iff.mp _ _ (@Tropic.Step.inv_good q51 _ _ rfl _ _) (@Tropic.Step.of_zero q51 _ _ q170)) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (@Tropic.spot_intro q51 _ 6 _ 19 rfl rfl) _ _ q167 (And.left (And.right (Mod.trim hs (a s) q164))) q173 (Tropic.Mag.rootMark q51 (Scale.v G)) :); have q178 := (fun
                                              (q175 : Tropic.Good q51 false false (t (trim s (a s) q164))) => have q176 := (Tropic.Step.of_zero q51 (t (trim s (a s) q164)) true q175 :); (@Iff.mp (0 < t (trim s (a s) q164))
                                              (¬Tropic.Good q51 true true (t (trim s (a s) q164))) (Tropic.Op.ltNot q51 q57 (t (trim s (a s) q164))) (t_pos (trim s (a s) q164)) q176 :) :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (@Tropic.spot_intro q51 _ 7 _ 19 rfl rfl) _ _ q167 (And.right (And.right (Mod.trim hs (a s) q164))) q178 (Tropic.Mag.rootMark q51 (Scale.v G)) :); have q180 := (Tropic.Mag.plus _ _ _ _ q169 _
                                              (Tropic.Mag.plus _ _ _ _ q174 _ q179) :); have q182 := (Tropic.Op.ltNot q51 q57 (HB.ell (I (trim s (a s) q164))) :); have q185 := (fun (q181 : Tropic.Good q51 false false (HB.ell (I (trim s
                                              (a s) q164)))) => have q183 := (Tropic.Step.of_zero q51 (HB.ell (I (trim s (a s) q164))) true q181 :); (@Iff.mp (0 < HB.ell (I (trim s (a s) q164))) (¬Tropic.Good q51 true true (HB.ell (I
                                              (trim s (a s) q164)))) q182 (HB.ell_pos (I (trim s (a s) q164))) q183 :) :); have q186 := (Tropic.Step.prod_nz q51 (t (trim s (a s) q164)) (HB.ell (I (trim s (a s) q164))) (t (trim s
                                              (a s) q164) * ell (trim s (a s) q164)) rfl q178 q185 :); have q187 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 7 (t (trim s (a s) q164)) 19 rfl rfl :); have q188 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 4 (HB.ell (I (trim s (a s) q164))) 19 rfl rfl :); have q189 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 8 (t (trim s (a s) q164) * ell (trim s (a s) q164)) 19 rfl rfl :); have q190 := (@Eq.refl
                                              (NSA.Obj.El q5) (t (trim s (a s) q164) * ell (trim s (a s) q164)) :); have q191 := (Tropic.Mag.ofMul _ _ _ _ q187 _ _ q188 _ _ q189 q190 q186 :); have q192 := (Tropic.Mag.ofUnit _ _
                                              (Scale.v G) _ (@Tropic.Mag.ofMul q51 _ _ _ q189 _ _ (@Tropic.spot_intro q51 _ 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q51 _ 0 _ 19 rfl rfl) (@Tropic.Op.divRow q51 _ _)
                                              (@Tropic.Step.prod_nz q51 _ _ _ (@Tropic.Op.divRow q51 _ _) q186 q173)) :); have q193 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q191 :); have q195 := (Tropic.Lin.ofZero _ _ true (HB.ell (I (trim s
                                              (a s) q164))) _ (@Tropic.Lin.rzNeg q51 _ _ (@Tropic.Lin.radd q51 _ _ _ (@Tropic.spot_intro q51 _ 3 _ 19 rfl rfl) _ _ q188 q63 _ q167 (@Tropic.Op.subRow q51 q63 _))) :);
                                              have q197 := (Tropic.Op.ltNot q51 (HB.ell (I (trim s (a s) q164))) q63 :); have q199 := (fun (q196 : ¬Tropic.Good q51 true false (Tropic.Op.sub q51 q63 (HB.ell (I (trim s (a s) q164))))) =>
                                              @Iff.mp (HB.ell (I (trim s (a s) q164)) < 1) _ q197 (ell_lt (trim s (a s) q164)) (@Iff.mpr _ _ (@Tropic.Op.leSub q51 q63 _) (@Tropic.Step.sign_cover q51 _ q196)) :);
                                              have q200 := (Tropic.spot_intro q51 ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1
                                                                                       (fun h => nu (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164))))
                                                                                       (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164)))
                                                                                       (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s (a s) q164)) (Tropic.fork q51 8
                                              (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164)))) (Tropic.fork q51 11
                                              (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164)))) (Tropic.fork q51 12
                                              (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 3 (Tropic.Op.sub q51 q63 (HB.ell (I (trim s (a s) q164)))) 19 rfl rfl :);
                                              have q201 := (Tropic.Lin.ofGood _ _ _ (HB.ell (I (trim s (a s) q164))) _ _ _ q200 (Classical.byContradiction q199) :); have q204 := (fun (q194 : ¬Tropic.Cmp q51 q52 (HB.ell (I (trim s
                                              (a s) q164))) q63) => have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q167 q194) (Tropic.Pack.spot
                                              (Nat.pow 19 3)) q201 :); (Tropic.Lin.finish q51 ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164))
                                                                                                   (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s
                                                                                                   (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I (trim s (a s) q164)))) fun h => HB.ell (I
                                                                                                   (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) true (HB.ell (I (trim s (a s) q164))) true (Tropic.Pack.spot (Nat.pow 19 4)) q188
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q195 _ q202) 0
                                              (@Tropic.checked q51 _ _ 19 rfl rfl) (@Iff.mp _ _ q182 (HB.ell_pos (I (trim s (a s) q164)))) :) :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ q188 _ _ q167 (Classical.byContradiction q204) q185
                                              (Tropic.Mag.twoMark q51 (Scale.v G)) :); have q207 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 1 (nu (trim s (a s) q164)) 19 rfl rfl :); have q208 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 0 (mu (trim s (a s) q164) / a (trim s (a s) q164)) 19 rfl rfl :);
                                              have q211 := (Tropic.checked q51 ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1
                                                                                    (fun h => nu (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4
                                                                                    (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69
                                                                                    fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s
                                              (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164)))) (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu
                                              (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164)))) (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164)))
                                              fun h => HB.b (I (trim s (a s) q164))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl :);
                                              have q215 := (Tropic.Lin.ofZero _ _ false (nu (trim s (a s) q164)) _ (@Tropic.Lin.rzNeg q51 _ _ (@Tropic.Lin.radd q51 _ _ _ (@Tropic.spot_intro q51 _ 2 _ 19 rfl rfl) _ _ q208 _ _ q207
                                              (@Tropic.Op.subRow q51 _ _))) :); have q217 := (Tropic.spot_intro q51 ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s
                                                                                                                         (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164))
                                                                                                                         (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h =>
                                                                                                                         Tropic.Op.sub q51 q63 (HB.ell (I (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69
                                                                                                                         fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s (a s) q164))
                                              (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 2 (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s
                                              (a s) q164))) 19 rfl rfl :); have q224 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164))) _ (@Tropic.Lin.rzPlus q51 _ _
                                              (@Tropic.Lin.radd q51 _ _ _ (@Tropic.spot_intro q51 _ 9 _ 19 rfl rfl) _ _ q207 _ _ (@Tropic.spot_intro q51 _ 10 _ 19 rfl rfl) (@Tropic.Op.subRow q51 _ _)) _
                                              (@Tropic.Lin.radd q51 _ _ _ q217 _ _ q208 _ _ q207 (@Tropic.Op.subRow q51 _ _))) :); have q228 := (fun (q226 : ¬Tropic.Good q51 true false (t (trim s (a s) q164))) => @Iff.mp (0 < t (trim s
                                              (a s) q164)) (¬Tropic.Good q51 true true (t (trim s (a s) q164))) (Tropic.Op.ltNot q51 q57 (t (trim s (a s) q164))) (t_pos (trim s (a s) q164)) (Tropic.Step.sign_cover _ _ q226) :);
                                              have q231 := (fun (q229 : ¬Tropic.Good q51 true false (HB.ell (I (trim s (a s) q164)))) => @Iff.mp (0 < HB.ell (I (trim s (a s) q164))) (¬Tropic.Good q51 true true (HB.ell (I (trim s
                                              (a s) q164)))) q182 (HB.ell_pos (I (trim s (a s) q164))) (Tropic.Step.sign_cover _ _ q229) :); have q232 := (Tropic.Step.prod_sign q51 (t (trim s (a s) q164)) (HB.ell (I (trim s (a s) q164))) (t
                                              (trim s (a s) q164) * ell (trim s (a s) q164)) rfl false false (Classical.byContradiction q228) (Classical.byContradiction q231) :); have q234 := (Tropic.Op.subRow q51 (HB.b (I (trim s
                                              (a s) q164))) (HB.a (I (trim s (a s) q164))) :); have q235 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 11 (Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s
                                              (a s) q164)))) 19 rfl rfl :); have q236 := (Tropic.spot_intro q51 ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s
                                                                                                                     (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu
                                                                                                                     (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63
                                                                                                                     (HB.ell (I (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s
                                                                                                                     (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s (a s) q164)) (Tropic.fork q51 8 (fun h => t
                                              (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164)))) (Tropic.fork q51 11 (Tropic.fork q51 10
                                              (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164)))) (Tropic.fork q51 12 (fun h => HB.a (I (trim s
                                              (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 12 (HB.a (I (trim s (a s) q164))) 19 rfl rfl :); have q237 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 13 (HB.b (I (trim s (a s) q164))) 19 rfl rfl :);
                                              have q238 := (Tropic.Lin.radd _ _ _ _ q235 _ _ q236 _ _ q237 q234 :); have q239 := (Tropic.Lin.ofZero _ _ true (HB.a (I (trim s (a s) q164))) _ (Tropic.Lin.rzNeg _ _ _ q238) :);
                                              have q241 := (Tropic.Op.ltNot q51 (HB.a (I (trim s (a s) q164))) (HB.b (I (trim s (a s) q164))) :); have q243 := (fun (q240 : ¬Tropic.Good q51 true false (Tropic.Op.sub q51 (HB.b (I (trim s
                                              (a s) q164))) (HB.a (I (trim s (a s) q164))))) => Iff.mp q241 (HB.lt (I (trim s (a s) q164))) (@Iff.mpr _ _ (@Tropic.Op.leSub q51 _ _) (@Tropic.Step.sign_cover q51 _ q240)) :);
                                              have q244 := (Tropic.Lin.ofGood _ _ _ (HB.a (I (trim s (a s) q164))) _ _ _ q235 (Classical.byContradiction q243) :); have q245 := (Tropic.Step.inv_good q51 (HB.b (I (trim s (a s) q164)))
                                              (Tropic.Op.inv q51 (HB.b (I (trim s (a s) q164)))) rfl true true :); have q249 := (fun (q233 : ¬Tropic.Good q51 true false (Tropic.Op.inv q51 (HB.b (I (trim s (a s) q164))))) =>
                                              have q246 := (Tropic.Lin.ofGood _ _ _ (HB.a (I (trim s (a s) q164))) _ _ _ q237 (Iff.mp q245 (Tropic.Step.sign_cover _ _ q233)) :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 13))) q246 (Tropic.Pack.spot (Nat.pow 19 11)) q244 :); (Tropic.Lin.finish q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) true (HB.a (I (trim s (a s) q164))) true (Tropic.Pack.spot (Nat.pow 19 12))
                                              (@Tropic.spot_intro q51 _ 12 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 12)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.spot (Nat.pow 19 11))))
                                              (Tropic.Lin.plus _ _ _ _ _ q239 _ q247) 0 (@Tropic.checked q51 _ _ 19 rfl rfl) (@Iff.mp _ _ q171 (HB.a_pos (I (trim s (a s) q164)))) :) :); have q250 := (Tropic.Step.prod_sign q51 (t (trim s
                                              (a s) q164) * ell (trim s (a s) q164)) (Tropic.Op.inv q51 (HB.b (I (trim s (a s) q164)))) (mu (trim s (a s) q164) / b (trim s (a s) q164)) (@Tropic.Op.divRow q51 _ _) false false q232
                                              (Classical.byContradiction q249) :); have q251 := (fun (q225 : Tropic.Promo q51 false (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164))) (mu (trim s
                                              (a s) q164) / b (trim s (a s) q164))) => Tropic.Step.promo_sign _ _ _ _ q225 q250 :); have q252 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 10 (mu (trim s (a s) q164) / b (trim s (a s) q164)) 19 rfl rfl :);
                                              have q253 := (Tropic.Lin.plus _ _ _ _ _ q224 (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q252 q251) :); have q254 := (Tropic.spot_intro q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) 9 (Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s
                                              (a s) q164))) 19 rfl rfl :); have q255 := (@Iff.mp _ (Tropic.Good q51 true true (Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (@Tropic.Op.leSub q51 _ _) (@And.left _ _ (@nu_bounds _)) :); have q256 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s
                                              (a s) q164))) _ _ _ q254 q255 :); have q266 := (fun (q165 : ¬Scale.Mod G (nu (trim s (a s) q164))) => have q206 := (Tropic.Step.cmp_z q51 (Scale.v G) (nu (trim s (a s) q164)) q63 q165 :);
                                              have q213 := (fun (q166 : Tropic.Cmp q51 q52 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164))) => have q209 := (Tropic.Mag.weak _ _ _ _ _ _ q207 _ _ q208 q166 q206
                                              (Tropic.Mag.twoMark q51 (Scale.v G)) :); have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q193 _ q192) _ (Tropic.Mag.plus _ _ _ _ q209 _ q205) :);
                                              have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ q167 _ _ q207 q165 q64 _ (Tropic.Mag.plus _ _ _ _ q180 _ q210) q211 :); (Tropic.Mag.finish _ _ q212 :) :);
                                              have q216 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q208 q213 :); have q221 := (fun (q214 : ¬Tropic.Cmp q51 q52 (nu (trim s (a s) q164)) (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu
                                              (trim s (a s) q164) / a (trim s (a s) q164)))) => have q218 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q217 q214 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                              (Nat.pow 19 0)) q216 (Tropic.Pack.spot (Nat.pow 19 2)) q218 :); (Tropic.Lin.finish _ _ _ _ false _ q207 _ (Tropic.Lin.plus _ _ _ _ _ q215 _ q219) 0
                                              (@Tropic.checked q51 _ _ 19 rfl rfl) q206 :) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ q207 _ _ (@Tropic.spot_intro q51 _ 2 _ 19 rfl rfl) (Classical.byContradiction q221) q206
                                              (Tropic.Mag.rootMark q51 q52) :); have q261 := (fun (q258 : Tropic.Good q51 true false (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) =>
                                              have q259 := (Tropic.Step.sign_zero _ _ q258 (@Iff.mp _ _ (@Tropic.Op.leSub q51 _ _) (@And.right _ _ (@nu_bounds _))) :); (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q221) q206 q259 :) :); have q263 := (fun (q223 : ¬Tropic.Cmp q51 q52 (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164))) (mu
                                              (trim s (a s) q164) / a (trim s (a s) q164))) => have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q256 (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q208 q223) :); (Tropic.Lin.finish q51
                                              ({ base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => mu (trim s (a s) q164) / a (trim s (a s) q164)) (Tropic.fork q51 1 (fun h => nu (trim s (a s) q164))
                                                   fun h => Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s (a s) q164)))) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => Tropic.Op.sub q51 q63 (HB.ell (I
                                                   (trim s (a s) q164)))) fun h => HB.ell (I (trim s (a s) q164))) (Tropic.fork q51 5 q69 fun h => (a (trim s (a s) q164))⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => t (trim s
                                              (a s) q164)) (Tropic.fork q51 8 (fun h => t (trim s (a s) q164) * ell (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (mu (trim s (a s) q164) / b (trim s (a s) q164)) (nu (trim s (a s) q164))))
                                              (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => mu (trim s (a s) q164) / b (trim s (a s) q164)) fun h => Tropic.Op.sub q51 (HB.b (I (trim s (a s) q164))) (HB.a (I (trim s (a s) q164))))
                                              (Tropic.fork q51 12 (fun h => HB.a (I (trim s (a s) q164))) fun h => HB.b (I (trim s (a s) q164))))) }) true (Tropic.Op.sub q51 (nu (trim s (a s) q164)) (mu (trim s (a s) q164) / a (trim s
                                              (a s) q164))) false (Tropic.Pack.spot (Nat.pow 19 2)) q217 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                              (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q253 _ q257) 0 (@Tropic.checked q51 _ _ 19 rfl rfl) q261 :) :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _ q217 _ _ q208
                                              (Classical.byContradiction q263) (@Tropic.Step.cmp_link q51 q52 _ _ (Classical.byContradiction q221) q206) (Tropic.Mag.rootMark q51 q52) :); have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (@Tropic.spot_intro q51 _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q51 _ 1 _ 19 rfl rfl) q213 (@Tropic.Step.prod_nz q51 _ _ _ (@Tropic.Op.divRow q51 _ _) q186 q173) _
                                              (Tropic.Mag.plus _ _ _ _ q222 _ q264) (@Tropic.checked q51 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q265 :) :); (Classical.byContradiction q266 :)
                                            exact fun (q1 : Probe) => have q163 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q8 := (fun
                                              (q7 : NSA.Obj.El q2.obj) => trim._proof_5 s (a s) (q4 q7) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push (Sigma q9) (fun ρ => ℝ) q5 (Transfer.Prog.push PUnit.{1} q9
                                              (fixed Stamp) Transfer.Prog.empty s) (a s)) q2 :); have q12 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q11 q6) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _
                                              (hf q2) (fun i => trim s (a s) (q4 i)) q12 :); have q14 := (Plot.app (@Scale.legal_mul G q2) (@legal_auto _ _ _ (Scale.instAllLegalR G) d q2) :); have q17 := (fun (q15 : NSA.Obj.El q2.obj) =>
                                              @instMulHy._proof_1 ℝ Real.instMul (t (trim s (a s) (q4 q15))) ((a (trim s (a s) (q4 q15)))⁻¹ - (b (trim s (a s) (q4 q15)))⁻¹) :); have q18 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                              (Option Unit))) Transfer.Prog.empty q2 :); have q20 := (fun (q19 : NSA.Obj.El q2.obj) => t._proof_1 (trim s (a s) (q4 q19)) :); have q21 := (@Transfer.Prog.plot_push _ _ q9 _ _ (fun i => trim s
                                              (a s) (q4 i)) q18 q12 :); have q22 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => t (trim s (a s) (q4 i))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q21) :); have q25 := (fun
                                              (q23 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℝ Real.instSub ((a (trim s (a s) (q4 q23)))⁻¹) ((b (trim s (a s) (q4 q23)))⁻¹) :); have q28 := (fun (q26 : NSA.Obj.El q2.obj) =>
                                              @instInvHy._proof_1 ℝ Real.instInv (a (trim s (a s) (q4 q26))) :); have q30 := (fun (q29 : NSA.Obj.El q2.obj) => HB.a._proof_1 (I (trim s (a s) (q4 q29))) :); have q32 := (fun
                                              (q31 : NSA.Obj.El q2.obj) => I._proof_1 (trim s (a s) (q4 q31)) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => I (trim s (a s) (q4 i))) q18
                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q21) :); have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => a (trim s (a s) (q4 i))) q18
                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q33) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q34) :); have q38 := (fun
                                              (q36 : NSA.Obj.El q2.obj) => @instInvHy._proof_1 ℝ Real.instInv (b (trim s (a s) (q4 q36))) :); have q40 := (fun (q39 : NSA.Obj.El q2.obj) => HB.b._proof_1 (I (trim s (a s) (q4 q39))) :);
                                              have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => b (trim s (a s) (q4 i))) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q33) :); have q42 := (Transfer.Prog.plot_push _
                                              (fun ρ => ℝ) q35 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q41) :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q22 (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q42) :);
                                              have q44 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' G q2) (fun i => nu (trim s (a s) (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q43) :);
                                              have q160 : (∀ (q45 : NSA.Obj.El q2.obj), Scale.Mod G (nu (trim s (a s) (q4 q45)))) := (fun (q45 : NSA.Obj.El q2.obj) => let q47 := (trim s (a s) (q4 q45) :); let q48 := (nu q47 :);
                                              let q53 := (a q47 :); let q54 := (mu q47 / q53 :); let q65 := (Tropic.Op.sub q51 q48 q54 :); let q66 := (I q47 :); let q67 := (HB.ell q66 :); let q68 := (Tropic.Op.sub q51 q63 q67 :);
                                              let q70 := (t q47 :); let q71 := (q70 * ell q47 :); let q72 := (mu q47 / b q47 :); let q73 := (HB.b q66 :); let q74 := (HB.a q66 :); let q75 := (Tropic.Op.sub q51 q73 q74 :);
                                              let q76 : (Tropic.Basis q51) := { base := 19, env := Tropic.fork q51 6 (Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => q54) (Tropic.fork q51 1 (fun h => q48) fun h => q65)) (Tropic.fork q51 4
                                                                                  (Tropic.fork q51 3 (fun h => q68) fun h => q67) (Tropic.fork q51 5 q69 fun h => q53⁻¹))) (Tropic.fork q51 9 (Tropic.fork q51 7 (fun h => q70)
                                              (Tropic.fork q51 8 (fun h => q71) fun h => Tropic.Op.sub q51 q72 q48)) (Tropic.fork q51 11 (Tropic.fork q51 10 (fun h => q72) fun h => q75) (Tropic.fork q51 12 (fun h => q74) fun h => q73))) };
                                              have q77 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) :); have q78 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q77) :); have q81 := (fun
                                              (q79 : Tropic.Good q51 false false q53⁻¹) => @Iff.mp (0 < q74) (¬Tropic.Good q51 true true q74) (Tropic.Op.ltNot q51 q57 q74) (HB.a_pos q66) (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q51 q74 _ rfl _ _) (@Tropic.Step.of_zero q51 _ _ q79)) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q76 6 (q53⁻¹) 19 rfl rfl) _ _
                                              (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) (@And.left _ _ (@And.right _ _ (@Mod.trim s G hs _ _))) q81 (Tropic.Mag.rootMark q51 (Scale.v G)) :); have q85 := (fun
                                              (q83 : Tropic.Good q51 false false q70) => @Iff.mp (0 < q70) (¬Tropic.Good q51 true true q70) (Tropic.Op.ltNot q51 q57 q70) (t_pos q47) (Tropic.Step.of_zero q51 q70 true q83) :);
                                              have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q76 7 q70 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) (@And.right _ _ (@And.right _ _
                                              (@Mod.trim s G hs _ _))) q85 (Tropic.Mag.rootMark q51 (Scale.v G)) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q78 2) _ (Tropic.Mag.plus _ _ _ _ q82 _ q86) :);
                                              have q90 := (fun (q88 : Tropic.Good q51 false false q67) => @Iff.mp (0 < q67) (¬Tropic.Good q51 true true q67) (Tropic.Op.ltNot q51 q57 q67) (HB.ell_pos q66)
                                              (Tropic.Step.of_zero q51 q67 true q88) :); have q91 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q51 q76 7 q70 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 4 q67 19 rfl rfl) _ _
                                              (Tropic.spot_intro q51 q76 8 q71 19 rfl rfl) rfl (Tropic.Step.prod_nz q51 q70 q67 q71 rfl q85 q90) :); have q92 := (Tropic.Step.prod_nz _ q71 _ q54 (Tropic.Op.divRow q51 q71 q74)
                                              (Tropic.Step.prod_nz q51 q70 q67 q71 rfl q85 q90) q81 :); have q93 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q51 q76 8 q71 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 6
                                              (q53⁻¹) 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl) (Tropic.Op.divRow q51 q71 q74) q92 :); have q94 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q91 :);
                                              have q95 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q93 :); have q98 := (Tropic.Lin.ofZero _ _ true q67 _ (@Tropic.Lin.rzNeg q51 q76 _ (@Tropic.Lin.radd q51 q76 q68 _
                                              (@Tropic.spot_intro q51 q76 3 q68 19 rfl rfl) q67 _ (Tropic.spot_intro q51 q76 4 q67 19 rfl rfl) q63 _ (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) (@Tropic.Op.subRow q51 q63 q67))) :);
                                              have q102 := (fun (q100 : ¬Tropic.Good q51 true false q68) => @Iff.mp (q67 < 1) _ (Tropic.Op.ltNot q51 q67 q63) (ell_lt q47) (@Iff.mpr _ _ (@Tropic.Op.leSub q51 q63 q67)
                                              (@Tropic.Step.sign_cover q51 q68 q100)) :); have q103 := (Tropic.Lin.ofGood _ _ _ q67 _ _ _ (Tropic.spot_intro q51 q76 3 q68 19 rfl rfl) (Classical.byContradiction q102) :); have q106 := (fun
                                              (q97 : ¬Tropic.Cmp q51 q52 q67 q63) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) q97 :); have q104 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q99 (Tropic.Pack.spot (Nat.pow 19 3)) q103 :); (Tropic.Lin.finish q51 q76 true q67 true (Tropic.Pack.spot (Nat.pow 19 4))
                                              (Tropic.spot_intro q51 q76 4 q67 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 3))))
                                              (Tropic.Lin.plus _ _ _ _ _ q98 _ q104) 0 (@Tropic.checked q51 q76 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q51 q57 q67) (HB.ell_pos q66)) :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q51 q76 4 q67 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) (Classical.byContradiction q106) q90 (Tropic.Mag.twoMark q51 (Scale.v G)) :);
                                              have q109 := (Tropic.checked q51 q76 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl :);
                                              have q113 := (Tropic.Lin.ofZero _ _ false q48 _ (@Tropic.Lin.rzNeg q51 q76 _ (@Tropic.Lin.radd q51 q76 q65 _ (Tropic.spot_intro q51 q76 2 q65 19 rfl rfl) q54 _
                                              (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl) q48 _ (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) (@Tropic.Op.subRow q51 q48 q54))) :); have q121 := (Tropic.Lin.ofZero _ _ true q65 _
                                              (@Tropic.Lin.rzPlus q51 q76 _ (@Tropic.Lin.radd q51 q76 _ _ (@Tropic.spot_intro q51 q76 9 _ 19 rfl rfl) q48 _ (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) q72 _
                                              (@Tropic.spot_intro q51 q76 10 q72 19 rfl rfl) (@Tropic.Op.subRow q51 q72 q48)) _ (@Tropic.Lin.radd q51 q76 q65 _ (Tropic.spot_intro q51 q76 2 q65 19 rfl rfl) q54 _
                                              (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl) q48 _ (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) (@Tropic.Op.subRow q51 q48 q54))) :); have q125 := (fun
                                              (q123 : ¬Tropic.Good q51 true false q70) => @Iff.mp (0 < q70) (¬Tropic.Good q51 true true q70) (Tropic.Op.ltNot q51 q57 q70) (t_pos q47) (Tropic.Step.sign_cover _ _ q123) :); have q128 := (fun
                                              (q126 : ¬Tropic.Good q51 true false q67) => @Iff.mp (0 < q67) (¬Tropic.Good q51 true true q67) (Tropic.Op.ltNot q51 q57 q67) (HB.ell_pos q66) (Tropic.Step.sign_cover _ _ q126) :);
                                              have q129 := (Tropic.Step.prod_sign q51 q70 q67 q71 rfl false false (Classical.byContradiction q125) (Classical.byContradiction q128) :); let q131 := (Tropic.Op.inv q51 q73 :);
                                              have q132 := (Tropic.Lin.ofZero _ _ true q74 _ (@Tropic.Lin.rzNeg q51 q76 _ (@Tropic.Lin.radd q51 q76 q75 _ (@Tropic.spot_intro q51 q76 11 q75 19 rfl rfl) q74 _
                                              (Tropic.spot_intro q51 q76 12 q74 19 rfl rfl) q73 _ (@Tropic.spot_intro q51 q76 13 q73 19 rfl rfl) (@Tropic.Op.subRow q51 q73 q74))) :); have q137 := (fun
                                              (q135 : ¬Tropic.Good q51 true false q75) => Iff.mp (Tropic.Op.ltNot q51 q74 q73) (HB.lt q66) (@Iff.mpr _ _ (@Tropic.Op.leSub q51 q73 q74) (@Tropic.Step.sign_cover q51 q75 q135)) :);
                                              have q138 := (Tropic.Lin.ofGood _ _ _ q74 _ _ _ (Tropic.spot_intro q51 q76 11 q75 19 rfl rfl) (Classical.byContradiction q137) :); have q141 := (fun (q130 : ¬Tropic.Good q51 true false q131) =>
                                              have q133 := (Iff.mp (Tropic.Step.inv_good q51 q73 q131 rfl true true) (Tropic.Step.sign_cover _ _ q130) :); have q134 := (Tropic.Lin.ofGood _ _ _ q74 _ _ _
                                              (Tropic.spot_intro q51 q76 13 q73 19 rfl rfl) q133 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q134 (Tropic.Pack.spot
                                              (Nat.pow 19 11)) q138 :); (Tropic.Lin.finish q51 q76 true q74 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q51 q76 12 q74 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q139) 0 (@Tropic.checked q51 q76 _ 19 rfl rfl) (@Iff.mp _ _
                                              (Tropic.Op.ltNot q51 q57 q74) (HB.a_pos q66)) :) :); have q142 := (Tropic.Step.prod_sign q51 q71 q131 q72 (Tropic.Op.divRow q51 q71 q73) false false q129 (Classical.byContradiction q141) :);
                                              have q143 := (fun (q122 : Tropic.Promo q51 false q65 q72) => Tropic.Step.promo_sign _ _ _ _ q122 q142 :); have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                              (Tropic.spot_intro q51 q76 10 q72 19 rfl rfl) q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ _ q121 (Tropic.Pack.spot (Nat.pow 19 10)) q144 :); have q146 := (Tropic.spot_intro q51 q76 9
                                              (Tropic.Op.sub q51 q72 q48) 19 rfl rfl :); have q147 := (@Iff.mp _ (Tropic.Good q51 true true (Tropic.Op.sub q51 q72 q48)) (Tropic.Op.leSub q51 q72 q48) (@And.left _ _ (@nu_bounds q47)) :);
                                              have q159 := (fun (q46 : ¬Scale.Mod G q48) => have q111 := (fun (q49 : Tropic.Cmp q51 q52 q48 q54) => have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) _ _
                                              (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl) q49 (Tropic.Step.cmp_z q51 (Scale.v G) q48 q63 q46) (Tropic.Mag.twoMark q51 (Scale.v G)) :); have q108 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.plus _ _ _ _ q94 _ q95) _ (Tropic.Mag.plus _ _ _ _ q96 _ q107) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q51 q76 5 q63 19 rfl rfl) _ _
                                              (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) q46 q64 _ (Tropic.Mag.plus _ _ _ _ q87 _ q108) q109 :); (Tropic.Mag.finish _ _ q110 :) :); have q114 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                              (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl) q111 :); have q118 := (fun (q112 : ¬Tropic.Cmp q51 q52 q48 q65) => have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                              (Tropic.spot_intro q51 q76 2 q65 19 rfl rfl) q112 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q114 (Tropic.Pack.spot (Nat.pow 19 2)) q115 :);
                                              (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q113 _ q116) 0 (@Tropic.checked q51 q76 _ 19 rfl rfl) (Tropic.Step.cmp_z q51
                                              (Scale.v G) q48 q63 q46) :) :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q76 1 q48 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 2 q65 19 rfl rfl)
                                              (Classical.byContradiction q118) (Tropic.Step.cmp_z q51 (Scale.v G) q48 q63 q46) (Tropic.Mag.rootMark q51 q52) :); have q153 := (fun (q150 : Tropic.Good q51 true false q65) =>
                                              have q151 := (Tropic.Step.sign_zero _ _ q150 (@Iff.mp _ _ (@Tropic.Op.leSub q51 q48 q54) (@And.right _ _ (@nu_bounds q47))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118)
                                              (Tropic.Step.cmp_z q51 (Scale.v G) q48 q63 q46) q151 :) :); have q155 := (fun (q120 : ¬Tropic.Cmp q51 q52 q65 q54) => have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                              (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl) q120 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q65 _ _ _ q146 q147)
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q148 :); (Tropic.Lin.finish q51 q76 true q65 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q51 q76 2 q65 19 rfl rfl)
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))
                                              (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                              (Tropic.Lin.plus _ _ _ _ _ q145 _ q149) 0 (@Tropic.checked q51 q76 _ 19 rfl rfl) q153 :) :); have q156 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) (Tropic.Step.cmp_z q51
                                              (Scale.v G) q48 q63 q46) :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q76 2 q65 19 rfl rfl) _ _ (Tropic.spot_intro q51 q76 0 q54 19 rfl rfl)
                                              (Classical.byContradiction q155) q156 (Tropic.Mag.rootMark q51 q52) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                              (@Tropic.spot_intro _ _ 1 q48 19 rfl rfl) q111 q92 _ (Tropic.Mag.plus _ _ _ _ q119 _ q157) (@Tropic.checked q51 q76 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q158 :) :);
                                              (Classical.byContradiction q159 :) :); have q161 := (@Plot.app _ _ _ _ _ _ _ _ q44 q160 (@plot_proof q2 _ q160) :); (Plot.app (Plot.app (@Scale.legal_sub G q2) q13) (Plot.app q14 q161) :) :);
                                              (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                 Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => f (trim s (a s) y) - d * Scale.res' G (nu (trim s (a s) y)) (q267 y)) q163 :))) (by 
                            (set_option backward.isDefEq.respectTransparency false in
                             have q2 := fun (q1 : ¬Scale.Mod G (a s)) => q1 (@And.left _ _ hs)
                             exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       let q5 := Tropic.Step.two q4
                                                                       let q6 := HB.b (I s)
                                                                       let q7 := HB.a (I s)
                                                                       have q9 := Tropic.Step.inv_good q4 q7 ((a s)⁻¹) rfl true true
                                                                       have q10 := Tropic.Step.inv_good q4 q7 ((a s)⁻¹) rfl false false
                                                                       have q13 := fun (q8 : Tropic.Good q4 false false q7) => have q11 := (Tropic.Step.of_zero q4 ((a s)⁻¹) true (Iff.mpr q10 q8) :);
                                                                         (@Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (HB.a_pos (I s)) (Iff.mp q9 q11) :)
                                                                       let q14 := Tropic.Step.one q4
                                                                       have q15 := Tropic.Step.cmp_link q4 (Scale.v G) q7 q14 (@And.left _ _ hs) q13
                                                                       have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q17 := Tropic.Op.sub q4 q6 (2 * a s)
                                                                       let q18 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q17)) (Tropic.fork q4 3
                                                                         (fun h => q14) (Tropic.fork q4 4 (fun h => 2 * a s) fun h => Tropic.Op.sub q4 q6 q7)) }
                                                                       have q19 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q14 13 rfl rfl) (@And.left _ _ hs) q13
                                                                         (Tropic.Mag.rootMark q4 (Scale.v G))
                                                                       have q21 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) 13 rfl rfl
                                                                       have q25 := Tropic.Op.scaleMul q4 2 q7 (2 * a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                       have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q18 4 (2 * a s) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) _ _ q25
                                                                       have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q17 _ (Tropic.spot_intro q4 q18 2 q17 13 rfl rfl) _ _
                                                                         (Tropic.spot_intro q4 q18 4 (2 * a s) 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) (@Tropic.Op.subRow q4 q6 _)))
                                                                       have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 5 _ 13 rfl rfl) q7 _
                                                                         (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (@Tropic.Lin.rzPlus q4 q18 _
                                                                         (@Tropic.Lin.rzNeg q4 q18 _ q26) _ (@Tropic.Lin.radd q4 q18 q17 _ (Tropic.spot_intro q4 q18 2 q17 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4
                                                                         (2 * a s) 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) (@Tropic.Op.subRow q4 q6 _)))
                                                                       have q41 := fun (q39 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 q7)) => Iff.mp (Tropic.Op.ltNot q4 q7 q6) (HB.lt (I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q7)
                                                                         (@Tropic.Step.sign_cover q4 _ q39))
                                                                       have q42 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q4 q18 5 _ 13 rfl rfl) (Classical.byContradiction q41)
                                                                       have q53 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                                       have q55 := fun (q1 : ¬Scale.Mod G (b s)) => have q23 := (fun (q2 : Tropic.Cmp q4 q5 q6 q7) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) q2 (Tropic.Step.cmp_z q4 (Scale.v G) q6 q14 q1) (Tropic.Mag.twoMark q4
                                                                         (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) q1 q15 _
                                                                         (Tropic.Mag.plus _ _ _ _ q19 _ q20) q21 :); (Tropic.Mag.finish _ _ q22 :) :); have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                         (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) q23 :); have q29 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q28 2 :); have q34 := (fun
                                                                         (q24 : ¬Tropic.Cmp q4 q5 q6 q17) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q18 2 q17 13 rfl rfl) q24 :);
                                                                         have q31 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.spot (Nat.pow 13 2)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (Tropic.Lin.ofZero _ _ false q6 _ q27) _ q31 :); (Tropic.Lin.finish q4 q18 false q6 false (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl)
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 13 0)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 2) (Tropic.Pack.spot (Nat.pow 13 2)))) q32 0
                                                                         (@Tropic.checked q4 q18 _ 13 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q6 q14 q1) :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q17 13 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z q4 (Scale.v G) q6 q14 q1)
                                                                         (Tropic.Mag.rootMark q4 q5) :); have q48 := (fun (q45 : Tropic.Good q4 true false q17) => have q46 := (Tropic.Step.sign_zero _ _ q45 (@Iff.mp _ _
                                                                         (@Tropic.Op.leSub q4 q6 _) (@Params.b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z q4 (Scale.v G) q6 q14 q1) q46 :) :);
                                                                         have q50 := (fun (q36 : ¬Tropic.Cmp q4 q5 q17 q7) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) q36 :);
                                                                         have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q38 (Tropic.Pack.spot (Nat.pow 13 5)) q42 :);
                                                                         have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q37) _ q43 :); (Tropic.Lin.finish q4 q18 true q17 false (Tropic.Pack.spot (Nat.pow 13 2))
                                                                         (Tropic.spot_intro q4 q18 2 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                         (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 13 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 5)))) q44 0 (@Tropic.checked q4 q18 _ 13 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q34) (Tropic.Step.cmp_z q4 (Scale.v G) q6 q14 q1) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q4 q18 2 q17 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) (Classical.byContradiction q50) q51 (Tropic.Mag.rootMark q4 q5) :);
                                                                         have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q6 13 rfl rfl) q23 q13 _
                                                                         (Tropic.Mag.plus _ _ _ _ q35 _ q52) q53 :); (Tropic.Mag.finish _ _ q54 :)
                                                                       exact Classical.byContradiction q55)) s.lt
    (fun x y => f (s.trim x y) - d * G.res' (s.trim x y).nu (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := trim s x y
                                                                 let q3 := nu q2
                                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                 let q7 := Tropic.Step.two q6
                                                                 let q8 := mu q2 / a q2
                                                                 let q10 := HB.a (I s)
                                                                 let q11 := Tropic.Step.zero q6
                                                                 have q12 := Tropic.Step.inv_good q6 q10 ((a s)⁻¹) rfl true true
                                                                 have q13 := Tropic.Step.inv_good q6 q10 ((a s)⁻¹) rfl false false
                                                                 have q16 := fun (q9 : Tropic.Good q6 false false q10) => have q14 := (Tropic.Step.of_zero q6 ((a s)⁻¹) true (Iff.mpr q13 q9) :);
                                                                   (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q11 q10) (HB.a_pos (I s)) (Iff.mp q12 q14) :)
                                                                 let q17 := Tropic.Step.one q6
                                                                 have q18 := Tropic.Step.cmp_link q6 (Scale.v G) q10 q17 (@And.left _ _ hs) q16
                                                                 let q19 := Tropic.Op.sub q6 q3 q8
                                                                 let q20 := I q2
                                                                 let q21 := HB.ell q20
                                                                 let q22 := t q2
                                                                 let q23 := q22 * ell q2
                                                                 let q24 := mu q2 / b q2
                                                                 let q25 := Tropic.Op.sub q6 q24 q3
                                                                 let q26 := HB.b q20
                                                                 let q27 := HB.a q20
                                                                 let q28 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q19))
                                                                                                    (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q17 q21) fun h => q21) (Tropic.fork q6 5 (fun h => q17) fun h => (a q2)⁻¹)))
                                                                                                    (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q22) (Tropic.fork q6 8 (fun h => q23) fun h => q25)) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                   (fun h => q24) fun h => Tropic.Op.sub q6 q26 q27) (Tropic.fork q6 12 (fun h => q27) fun h => q26))) }
                                                                 have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl)
                                                                 have q30 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q29)
                                                                 have q33 := fun (q31 : Tropic.Good q6 false false (a q2)⁻¹) => @Iff.mp (0 < q27) (¬Tropic.Good q6 true true q27) (Tropic.Op.ltNot q6 q11 q27) (HB.a_pos q20) (@Iff.mp _ _
                                                                   (@Tropic.Step.inv_good q6 q27 _ rfl _ _) (@Tropic.Step.of_zero q6 _ _ q31))
                                                                 have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 6 ((a q2)⁻¹) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl) (And.left (@And.right _ _
                                                                   (@Mod.trim s G hs x y))) q33 (Tropic.Mag.rootMark q6 (Scale.v G))
                                                                 have q35 := And.right (@And.right _ _ (@Mod.trim s G hs x y))
                                                                 have q38 := fun (q36 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q11 q22) (t_pos q2)
                                                                   (Tropic.Step.of_zero q6 q22 true q36)
                                                                 have q39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 7 q22 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl) q35 q38 (Tropic.Mag.rootMark q6
                                                                   (Scale.v G))
                                                                 have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q30 2) _ (Tropic.Mag.plus _ _ _ _ q34 _ q39)
                                                                 have q43 := fun (q41 : Tropic.Good q6 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q11 q21) (HB.ell_pos q20)
                                                                   (Tropic.Step.of_zero q6 q21 true q41)
                                                                 have q44 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q28 7 q22 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 4 q21 19 rfl rfl) _ _
                                                                   (Tropic.spot_intro q6 q28 8 q23 19 rfl rfl) rfl (Tropic.Step.prod_nz q6 q22 q21 q23 rfl q38 q43)
                                                                 have q45 := Tropic.Step.prod_nz _ q23 _ q8 (Tropic.Op.divRow q6 q23 q27) (Tropic.Step.prod_nz q6 q22 q21 q23 rfl q38 q43) q33
                                                                 have q46 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q28 8 q23 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 ((a q2)⁻¹) 19 rfl rfl) _ _
                                                                   (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) (Tropic.Op.divRow q6 q23 q27) q45
                                                                 have q47 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q44
                                                                 have q48 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46
                                                                 have q51 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 3 _ 19 rfl rfl) q21 _
                                                                   (Tropic.spot_intro q6 q28 4 q21 19 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl) (@Tropic.Op.subRow q6 q17 q21)))
                                                                 have q55 := fun (q53 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q17 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q6 q21 q17) (ell_lt q2) (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q6 q17 q21) (@Tropic.Step.sign_cover q6 _ q53))
                                                                 have q56 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q28 3 _ 19 rfl rfl) (Classical.byContradiction q55)
                                                                 have q59 := fun (q50 : ¬Tropic.Cmp q6 q7 q21 q17) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl) q50 :);
                                                                   have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q52 (Tropic.Pack.spot (Nat.pow 19 3)) q56 :);
                                                                   (Tropic.Lin.finish q6 q28 true q21 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q6 q28 4 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q57) 0 (@Tropic.checked q6 q28 _ 19 rfl rfl)
                                                                      (@Iff.mp _ _ (Tropic.Op.ltNot q6 q11 q21) (HB.ell_pos q20)) :)
                                                                 have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl) (Classical.byContradiction q59) q43
                                                                   (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                 have q62 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                                 have q66 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (Tropic.spot_intro q6 q28 2 q19 19 rfl rfl) q8 _
                                                                   (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                                 have q74 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.radd q6 q28 q25 _ (@Tropic.spot_intro q6 q28 9 q25 19 rfl rfl) q3 _
                                                                   (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) q24 _ (@Tropic.spot_intro q6 q28 10 q24 19 rfl rfl) (@Tropic.Op.subRow q6 q24 q3)) _ (@Tropic.Lin.radd q6 q28 q19 _
                                                                   (Tropic.spot_intro q6 q28 2 q19 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                                 have q78 := fun (q76 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q11 q22) (t_pos q2)
                                                                   (Tropic.Step.sign_cover _ _ q76)
                                                                 have q81 := fun (q79 : ¬Tropic.Good q6 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q11 q21) (HB.ell_pos q20)
                                                                   (Tropic.Step.sign_cover _ _ q79)
                                                                 have q82 := Tropic.Step.prod_sign q6 q22 q21 q23 rfl false false (Classical.byContradiction q78) (Classical.byContradiction q81)
                                                                 let q84 := Tropic.Op.inv q6 q26
                                                                 have q85 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 11 _ 19 rfl rfl) q27 _
                                                                   (Tropic.spot_intro q6 q28 12 q27 19 rfl rfl) q26 _ (@Tropic.spot_intro q6 q28 13 q26 19 rfl rfl) (@Tropic.Op.subRow q6 q26 q27)))
                                                                 have q90 := fun (q88 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q26 q27)) => Iff.mp (Tropic.Op.ltNot q6 q27 q26) (HB.lt q20) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q26 q27)
                                                                   (@Tropic.Step.sign_cover q6 _ q88))
                                                                 have q91 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q6 q28 11 _ 19 rfl rfl) (Classical.byContradiction q90)
                                                                 have q94 := fun (q83 : ¬Tropic.Good q6 true false q84) => have q86 := (Iff.mp (Tropic.Step.inv_good q6 q26 q84 rfl true true) (Tropic.Step.sign_cover _ _ q83) :);
                                                                   have q87 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q28 13 q26 19 rfl rfl) q86 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 19 13))) q87 (Tropic.Pack.spot (Nat.pow 19 11)) q91 :);
                                                                   (Tropic.Lin.finish q6 q28 true q27 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q6 q28 12 q27 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q92) 0 (@Tropic.checked q6 q28 _ 19 rfl rfl)
                                                                      (@Iff.mp _ _ (Tropic.Op.ltNot q6 q11 q27) (HB.a_pos q20)) :)
                                                                 have q95 := Tropic.Step.prod_sign q6 q23 q84 q24 (Tropic.Op.divRow q6 q23 q26) false false q82 (Classical.byContradiction q94)
                                                                 have q96 := fun (q75 : Tropic.Promo q6 false q19 q24) => Tropic.Step.promo_sign _ _ _ _ q75 q95
                                                                 have q97 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 10 q24 19 rfl rfl) q96
                                                                 have q98 := Tropic.Lin.plus _ _ _ _ _ q74 (Tropic.Pack.spot (Nat.pow 19 10)) q97
                                                                 have q99 := @Iff.mp _ (Tropic.Good q6 true true q25) (Tropic.Op.leSub q6 q24 q3) (@And.left _ _ (@nu_bounds q2))
                                                                 have q100 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q28 9 q25 19 rfl rfl) q99
                                                                 have q112 := fun (q1 : ¬Scale.Mod G q3) => have q64 := (fun (q4 : Tropic.Cmp q6 q7 q3 q8) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                   (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) q4 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) (Tropic.Mag.twoMark q6
                                                                   (Scale.v G)) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) _ (Tropic.Mag.plus _ _ _ _ q49 _ q60) :);
                                                                   have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q17 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) q1 q18 _
                                                                   (Tropic.Mag.plus _ _ _ _ q40 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) q64 :); have q71 := (fun (q65 : ¬Tropic.Cmp q6 q7 q3 q19) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q6 q28 2 q19 19 rfl rfl) q65 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q67 (Tropic.Pack.spot (Nat.pow 19 2)) q68 :);
                                                                   (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q6 q28 _ 19 rfl rfl)
                                                                   (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) :) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q3 19 rfl rfl) _ _
                                                                   (Tropic.spot_intro q6 q28 2 q19 19 rfl rfl) (Classical.byContradiction q71) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) (Tropic.Mag.rootMark q6 q7) :); have q106 := (fun
                                                                   (q103 : Tropic.Good q6 true false q19) => have q104 := (Tropic.Step.sign_zero _ _ q103 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 q8) (@And.right _ _ (@nu_bounds q2))) :);
                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) q104 :) :); have q108 := (fun (q73 : ¬Tropic.Cmp q6 q7 q19 q8) =>
                                                                   have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) q73 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 19 9))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q101 :); (Tropic.Lin.finish q6 q28 true q19 false (Tropic.Pack.spot
                                                                   (Nat.pow 19 2)) (Tropic.spot_intro q6 q28 2 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q102) 0
                                                                   (@Tropic.checked q6 q28 _ 19 rfl rfl) q106 :) :); have q109 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) :);
                                                                   have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q19 19 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 19 rfl rfl) (Classical.byContradiction q108) q109
                                                                   (Tropic.Mag.rootMark q6 q7) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 19 rfl rfl) q64 q45 _
                                                                   (Tropic.Mag.plus _ _ _ _ q72 _ q110) (@Tropic.checked q6 q28 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :)
                                                                 exact Classical.byContradiction q112)))
    (d * G.res (s.t/s.a^3)) ?_ ?_
  · intro x y i j k
    have w := s.split_trim le_rfl i j k
    unfold Scale.res'
    rw [← w.nu,Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := trim s (a s) x
                                  let q3 := nu q2
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.two q6
                                  let q8 := a q2
                                  let q9 := mu q2 / q8
                                  let q11 := HB.a (I s)
                                  let q12 := Tropic.Step.zero q6
                                  have q13 := Tropic.Step.inv_good q6 q11 ((a s)⁻¹) rfl true true
                                  have q14 := Tropic.Step.inv_good q6 q11 ((a s)⁻¹) rfl false false
                                  have q17 := fun (q10 : Tropic.Good q6 false false q11) => have q15 := (Tropic.Step.of_zero q6 ((a s)⁻¹) true (Iff.mpr q14 q10) :);
                                    (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q12 q11) (HB.a_pos (I s)) (Iff.mp q13 q15) :)
                                  let q18 := Tropic.Step.one q6
                                  have q19 := Tropic.Step.cmp_link q6 (Scale.v G) q11 q18 (@And.left _ _ hs) q17
                                  let q20 := Tropic.Op.sub q6 q3 q9
                                  let q21 := I q2
                                  let q22 := HB.ell q21
                                  let q23 := t q2
                                  let q24 := q23 * ell q2
                                  let q25 := mu q2 / b q2
                                  let q26 := Tropic.Op.sub q6 q25 q3
                                  let q27 := HB.a q21
                                  let q28 := trim s (a s) y
                                  let q29 := HB.a (I q28)
                                  let q30 := HB.b q21
                                  let q31 := I (trim s x y)
                                  let q32 := HB.b q31
                                  let q33 := HB.b (I q28)
                                  have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q35 := 2 * a q28
                                  let q36 := Tropic.Op.sub q6 q33 q35
                                  let q37 : (Tropic.Basis q6) := { base := 37, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q3) fun h => q20)) (Tropic.fork q6 3
                                                                     (fun h => Tropic.Op.sub q6 q18 q22) (Tropic.fork q6 4 (fun h => q22) fun h => q18))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q8⁻¹) (Tropic.fork q6 7 (fun h => q23)
                                                                     fun h => q24)) (Tropic.fork q6 9 (fun h => q26) (Tropic.fork q6 10 (fun h => q25) fun h => Tropic.Op.sub q6 q27 q29)))) (Tropic.fork q6 17 (Tropic.fork q6 14
                                    (Tropic.fork q6 12 (fun h => q29) (Tropic.fork q6 13 (fun h => q27) fun h => Tropic.Op.sub q6 q30 (HB.a q31))) (Tropic.fork q6 15 (fun h => HB.a q31) (Tropic.fork q6 16 (fun h => q30) fun h =>
                                    Tropic.Op.sub q6 q32 q33))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => q33) (Tropic.fork q6 19 (fun h => q32) fun h => Tropic.Op.sub q6 q30 q27)) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q32
                                    (HB.a q31)) (Tropic.fork q6 22 (fun h => q35) fun h => q36)))) }
                                  have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl)
                                  have q39 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q38)
                                  have q42 := fun (q40 : Tropic.Good q6 false false q8⁻¹) => @Iff.mp (0 < q27) (¬Tropic.Good q6 true true q27) (Tropic.Op.ltNot q6 q12 q27) (HB.a_pos q21) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q27 _ rfl _ _)
                                    (@Tropic.Step.of_zero q6 _ _ q40))
                                  have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 6 (q8⁻¹) 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl) (And.left (And.right (Mod.trim hs (a s) x))) q42
                                    (Tropic.Mag.rootMark q6 (Scale.v G))
                                  have q46 := fun (q44 : Tropic.Good q6 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q6 true true q23) (Tropic.Op.ltNot q6 q12 q23) (t_pos q2) (Tropic.Step.of_zero q6 q23 true q44)
                                  have q47 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 7 q23 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl) (And.right (And.right (Mod.trim hs (a s) x))) q46 (Tropic.Mag.rootMark q6
                                    (Scale.v G))
                                  have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q39 2) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47)
                                  have q51 := fun (q49 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q12 q22) (HB.ell_pos q21) (Tropic.Step.of_zero q6 q22 true q49)
                                  have q52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q37 7 q23 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 4 q22 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 8 q24 37 rfl rfl) rfl
                                    (Tropic.Step.prod_nz q6 q23 q22 q24 rfl q46 q51)
                                  have q53 := Tropic.Step.prod_nz _ q24 _ q9 (Tropic.Op.divRow q6 q24 q27) (Tropic.Step.prod_nz q6 q23 q22 q24 rfl q46 q51) q42
                                  have q54 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q37 8 q24 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 6 (q8⁻¹) 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl)
                                    (Tropic.Op.divRow q6 q24 q27) q53
                                  have q55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q52
                                  have q56 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q54
                                  have q59 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 3 _ 37 rfl rfl) q22 _ (Tropic.spot_intro q6 q37 4 q22 37 rfl rfl) q18 _
                                    (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl) (@Tropic.Op.subRow q6 q18 q22)))
                                  have q63 := fun (q61 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q18 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q6 q22 q18) (ell_lt q2) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q18 q22)
                                    (@Tropic.Step.sign_cover q6 _ q61))
                                  have q64 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q6 q37 3 _ 37 rfl rfl) (Classical.byContradiction q63)
                                  have q67 := fun (q58 : ¬Tropic.Cmp q6 q7 q22 q18) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl) q58 :); have q65 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) q60 (Tropic.Pack.spot (Nat.pow 37 3)) q64 :);
                                    (Tropic.Lin.finish q6 q37 true q22 true (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.spot_intro q6 q37 4 q22 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))
                                       (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0 (@Tropic.checked q6 q37 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q12 q22) (HB.ell_pos q21)) :)
                                  have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 4 q22 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl) (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q6 (Scale.v G))
                                  have q70 := Tropic.checked q6 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot
                                    (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))))) 37 rfl rfl
                                  have q74 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 q20 _ (Tropic.spot_intro q6 q37 2 q20 37 rfl rfl) q9 _ (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl) q3 _
                                    (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) (@Tropic.Op.subRow q6 q3 q9)))
                                  have q82 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q6 q37 _ (@Tropic.Lin.radd q6 q37 q26 _ (@Tropic.spot_intro q6 q37 9 q26 37 rfl rfl) q3 _ (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) q25 _
                                    (@Tropic.spot_intro q6 q37 10 q25 37 rfl rfl) (@Tropic.Op.subRow q6 q25 q3)) _ (@Tropic.Lin.radd q6 q37 q20 _ (Tropic.spot_intro q6 q37 2 q20 37 rfl rfl) q9 _
                                    (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl) q3 _ (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) (@Tropic.Op.subRow q6 q3 q9)))
                                  have q86 := fun (q84 : ¬Tropic.Good q6 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q6 true true q23) (Tropic.Op.ltNot q6 q12 q23) (t_pos q2) (Tropic.Step.sign_cover _ _ q84)
                                  have q89 := fun (q87 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q12 q22) (HB.ell_pos q21) (Tropic.Step.sign_cover _ _ q87)
                                  have q90 := Tropic.Step.prod_sign q6 q23 q22 q24 rfl false false (Classical.byContradiction q86) (Classical.byContradiction q89)
                                  have q92 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 11 _ 37 rfl rfl) q29 _ (@Tropic.spot_intro q6 q37 12 q29 37 rfl rfl) q27 _
                                    (@Tropic.spot_intro q6 q37 13 q27 37 rfl rfl) (@Tropic.Op.subRow q6 q27 q29))) 2
                                  have q93 := Tropic.Lin.rzPlus _ _ _ q92 _ (@Tropic.Lin.rzPlus q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 15 _ 37 rfl rfl) q30 _
                                    (Tropic.spot_intro q6 q37 16 q30 37 rfl rfl) (@Tropic.Op.subRow q6 q30 _)) _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 17 _ 37 rfl rfl) q33 _
                                    (@Tropic.spot_intro q6 q37 18 q33 37 rfl rfl) q32 _ (@Tropic.spot_intro q6 q37 19 q32 37 rfl rfl) (@Tropic.Op.subRow q6 q32 q33)))
                                  have q94 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 20 _ 37 rfl rfl) q27 _ (@Tropic.spot_intro q6 q37 13 q27 37 rfl rfl) q30 _
                                    (Tropic.spot_intro q6 q37 16 q30 37 rfl rfl) (@Tropic.Op.subRow q6 q30 q27))) 2
                                  have q95 := Tropic.Lin.rzPlus _ _ _ q94 _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 21 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 15 _ 37 rfl rfl) q32 _
                                    (@Tropic.spot_intro q6 q37 19 q32 37 rfl rfl) (@Tropic.Op.subRow q6 q32 _)))
                                  have q96 := Tropic.Op.scaleMul q6 2 q29 q35 1 2 rfl (Tropic.Op.castRow q6 2)
                                  have q97 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q37 22 q35 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 12 q29 37 rfl rfl) _ _ q96
                                  have q98 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q37 23 q36 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 22 q35 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 18 q33 37 rfl rfl)
                                    (Tropic.Op.subRow q6 q33 q35)
                                  have q99 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q97) _ q98
                                  have q100 := Tropic.Lin.rzPlus _ _ _ q93 _ (Tropic.Lin.rzPlus _ _ _ q95 _ q99)
                                  have q101 := Tropic.spot_intro q6 q37 11 (Tropic.Op.sub q6 q27 q29) 37 rfl rfl
                                  have q102 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q27 q29) (@And.left _ _ w))
                                  have q103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q101 q102) 2
                                  have q104 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q30 _) (@And.left _ _ (@And.right _ _ w)))
                                  have q105 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q37 14 _ 37 rfl rfl) q104
                                  have q106 := Tropic.Lin.plus _ _ _ _ _ q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q105
                                  have q107 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q100) _ q106
                                  have q108 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q32 q33)) (Tropic.Op.eqSub q6 q32 q33) (@And.left _ _ (@And.right _ _ (@And.right _ _ w)))
                                  have q109 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q37 17 _ 37 rfl rfl) (Tropic.Step.of_zero _ _ true q108)
                                  have q112 := fun (q110 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q27)) => Iff.mp (Tropic.Op.ltNot q6 q27 q30) (HB.lt q21) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q30 q27)
                                    (@Tropic.Step.sign_cover q6 _ q110))
                                  have q113 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q37 20 _ 37 rfl rfl) (Classical.byContradiction q112)
                                  have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 20)) q113 2
                                  have q115 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q109 _ q114
                                  have q118 := fun (q116 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q32 (HB.a q31))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a q31) q32) (HB.lt q31) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q32 _)
                                    (@Tropic.Step.sign_cover q6 _ q116))
                                  have q119 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q37 21 _ 37 rfl rfl) (Classical.byContradiction q118)
                                  have q120 := @Iff.mp _ (Tropic.Good q6 true true q36) (Tropic.Op.leSub q6 q33 q35) (Params.b_le q28)
                                  have q121 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q37 23 q36 37 rfl rfl) q120
                                  have q122 := Tropic.Lin.plus q6 q37 true q30 (Tropic.Pack.spot (Nat.pow 37 21)) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) q121
                                  have q123 := Tropic.Lin.plus _ _ _ _ _ q107 _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q122)
                                  have q125 := fun (q91 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q37 true q30 false (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.spot_intro q6 q37 16 q30 37 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 12)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 37 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 37 16))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 37 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 37 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))))))
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 37 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 20)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23)))))) q123 0
                                    (@Tropic.checked q6 q37 _ 37 rfl rfl) q91
                                  have q126 := Iff.mpr (@Tropic.Step.inv_good q6 q30 _ rfl _ _) (Classical.byContradiction q125)
                                  have q127 := Tropic.Step.prod_sign q6 q24 (Tropic.Op.inv q6 q30) q25 (Tropic.Op.divRow q6 q24 q30) false false q90 q126
                                  have q128 := fun (q83 : Tropic.Promo q6 false q20 q25) => Tropic.Step.promo_sign _ _ _ _ q83 q127
                                  have q129 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q37 10 q25 37 rfl rfl) q128
                                  have q130 := Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.spot (Nat.pow 37 10)) q129
                                  have q131 := @Iff.mp _ (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q25 q3) (@And.left _ _ (@nu_bounds q2))
                                  have q132 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q37 9 q26 37 rfl rfl) q131
                                  have q144 := fun (q1 : ¬Scale.Mod G q3) => have q72 := (fun (q4 : Tropic.Cmp q6 q7 q3 q9) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl) q4 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q18 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q69 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.plus _ _ _ _ q55 _ q56) _ (Tropic.Mag.plus _ _ _ _ q57 _ q68) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 5 q18 37 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q48 _ q69) q70 :); (Tropic.Mag.finish _ _ q71 :) :); have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                    (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl) q72 :); have q79 := (fun (q73 : ¬Tropic.Cmp q6 q7 q3 q20) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                    (Tropic.spot_intro q6 q37 2 q20 37 rfl rfl) q73 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) q75 (Tropic.Pack.spot (Nat.pow 37 2)) q76 :);
                                    (Tropic.Lin.finish q6 q37 false q3 false (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
                                    (Nat.pow 37 2)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) 0 (@Tropic.checked q6 q37 _ 37 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q18 q1) :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q6 q37 1 q3 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 2 q20 37 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q18 q1) (Tropic.Mag.rootMark q6 q7) :);
                                    have q138 := (fun (q135 : Tropic.Good q6 true false q20) => have q136 := (Tropic.Step.sign_zero _ _ q135 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 q9) (@And.right _ _ (@nu_bounds q2))) :);
                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q18 q1) q136 :) :); have q140 := (fun (q81 : ¬Tropic.Cmp q6 q7 q20 q9) =>
                                    have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl) q81 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q132
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q133 :); (Tropic.Lin.finish q6 q37 true q20 false (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro q6 q37 2 q20 37 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.spot (Nat.pow 37 10)))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q134) 0
                                    (@Tropic.checked q6 q37 _ 37 rfl rfl) q138 :) :); have q141 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q18 q1) :);
                                    have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q20 37 rfl rfl) _ _ (Tropic.spot_intro q6 q37 0 q9 37 rfl rfl) (Classical.byContradiction q140) q141 (Tropic.Mag.rootMark q6 q7) :);
                                    have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 37 rfl rfl) q72 q53 _ (Tropic.Mag.plus _ _ _ _ q80 _ q142)
                                    (@Tropic.checked q6 q37 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :)
                                  exact Classical.byContradiction q144)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 := trim s x y
                                                                              let q3 := nu q2
                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                              let q7 := Tropic.Step.two q6
                                                                              let q8 := mu q2 / a q2
                                                                              let q10 := HB.a (I s)
                                                                              let q11 := Tropic.Step.zero q6
                                                                              have q12 := Tropic.Step.inv_good q6 q10 ((a s)⁻¹) rfl true true
                                                                              have q13 := Tropic.Step.inv_good q6 q10 ((a s)⁻¹) rfl false false
                                                                              have q16 := fun (q9 : Tropic.Good q6 false false q10) => have q14 := (Tropic.Step.of_zero q6 ((a s)⁻¹) true (Iff.mpr q13 q9) :);
                                                                                (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q11 q10) (HB.a_pos (I s)) (Iff.mp q12 q14) :)
                                                                              let q17 := Tropic.Step.one q6
                                                                              have q18 := Tropic.Step.cmp_link q6 (Scale.v G) q10 q17 (@And.left _ _ hs) q16
                                                                              let q19 := Tropic.Op.sub q6 q3 q8
                                                                              let q20 := I q2
                                                                              let q21 := HB.ell q20
                                                                              let q22 := t q2
                                                                              let q23 := q22 * ell q2
                                                                              let q24 := mu q2 / b q2
                                                                              let q25 := Tropic.Op.sub q6 q24 q3
                                                                              let q26 := I (trim s (a s) x)
                                                                              let q27 := HB.a q26
                                                                              let q28 := trim s (a s) y
                                                                              let q29 := HB.a (I q28)
                                                                              let q30 := HB.a q20
                                                                              let q31 := HB.b q20
                                                                              let q32 := HB.b (I q28)
                                                                              have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                              let q34 := 2 * a q28
                                                                              let q35 := Tropic.Op.sub q6 q32 q34
                                                                              let q36 : (Tropic.Basis q6) := { base := 45, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1
                                                                                                                 (fun h => q3) fun h => q19)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q17 q21) (Tropic.fork q6 4 (fun h => q21) fun h =>
                                                                                                                 q17))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => (a q2)⁻¹) (Tropic.fork q6 7 (fun h => q22) fun h => q23))
                                                                                                                 (Tropic.fork q6 9 (fun h => q25) (Tropic.fork q6 10 (fun h => q24) fun h => Tropic.Op.sub q6 q27 q29)))) (Tropic.fork q6 17
                                                                                (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => q29) (Tropic.fork q6 13 (fun h => q27) fun h => Tropic.Op.sub q6 (HB.b q26) q30)) (Tropic.fork q6 15 (fun h =>
                                                                                q30) (Tropic.fork q6 16 (fun h => HB.b q26) fun h => Tropic.Op.sub q6 q31 q32))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => q32) (Tropic.fork q6 19
                                                                                (fun h => q31) fun h => Tropic.Op.sub q6 (HB.b q26) q27)) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q31 q30) (Tropic.fork q6 22 (fun h => q34) fun h =>
                                                                                q35)))) }
                                                                              have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl)
                                                                              have q38 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q37)
                                                                              have q41 := fun (q39 : Tropic.Good q6 false false (a q2)⁻¹) => @Iff.mp (0 < q30) (¬Tropic.Good q6 true true q30) (Tropic.Op.ltNot q6 q11 q30) (HB.a_pos q20)
                                                                                (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q30 _ rfl _ _) (@Tropic.Step.of_zero q6 _ _ q39))
                                                                              have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 6 ((a q2)⁻¹) 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl) (And.left
                                                                                (@And.right _ _ (@Mod.trim s G hs x y))) q41 (Tropic.Mag.rootMark q6 (Scale.v G))
                                                                              have q43 := And.right (@And.right _ _ (@Mod.trim s G hs x y))
                                                                              have q46 := fun (q44 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q11 q22) (t_pos q2)
                                                                                (Tropic.Step.of_zero q6 q22 true q44)
                                                                              have q47 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 7 q22 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl) q43 q46
                                                                                (Tropic.Mag.rootMark q6 (Scale.v G))
                                                                              have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q38 2) _ (Tropic.Mag.plus _ _ _ _ q42 _ q47)
                                                                              have q51 := fun (q49 : Tropic.Good q6 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q11 q21) (HB.ell_pos q20)
                                                                                (Tropic.Step.of_zero q6 q21 true q49)
                                                                              have q52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q36 7 q22 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 4 q21 45 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q36 8 q23 45 rfl rfl) rfl (Tropic.Step.prod_nz q6 q22 q21 q23 rfl q46 q51)
                                                                              have q53 := Tropic.Step.prod_nz _ q23 _ q8 (Tropic.Op.divRow q6 q23 q30) (Tropic.Step.prod_nz q6 q22 q21 q23 rfl q46 q51) q41
                                                                              have q54 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q36 8 q23 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 6 ((a q2)⁻¹) 45 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) (Tropic.Op.divRow q6 q23 q30) q53
                                                                              have q55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q52
                                                                              have q56 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q54
                                                                              have q59 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 3 _ 45 rfl rfl) q21 _
                                                                                (Tropic.spot_intro q6 q36 4 q21 45 rfl rfl) q17 _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl) (@Tropic.Op.subRow q6 q17 q21)))
                                                                              have q63 := fun (q61 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q17 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q6 q21 q17) (ell_lt q2) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q6 q17 q21) (@Tropic.Step.sign_cover q6 _ q61))
                                                                              have q64 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q36 3 _ 45 rfl rfl) (Classical.byContradiction q63)
                                                                              have q67 := fun (q58 : ¬Tropic.Cmp q6 q7 q21 q17) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl) q58 :);
                                                                                have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) q60 (Tropic.Pack.spot (Nat.pow 45 3)) q64 :);
                                                                                (Tropic.Lin.finish q6 q36 true q21 true (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.spot_intro q6 q36 4 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 45 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.spot (Nat.pow 45 3))))
                                                                                   (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0 (@Tropic.checked q6 q36 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q11 q21) (HB.ell_pos q20)) :)
                                                                              have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 4 q21 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl)
                                                                                (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                                              have q70 := Tropic.checked q6 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 45 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7))
                                                                                (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8))
                                                                                (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 45 4)))))))) 45 rfl rfl
                                                                              have q74 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q19 _ (Tropic.spot_intro q6 q36 2 q19 45 rfl rfl) q8 _
                                                                                (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) q3 _ (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                                              have q82 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q6 q36 _ (@Tropic.Lin.radd q6 q36 q25 _ (@Tropic.spot_intro q6 q36 9 q25 45 rfl rfl) q3 _
                                                                                (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl) q24 _ (@Tropic.spot_intro q6 q36 10 q24 45 rfl rfl) (@Tropic.Op.subRow q6 q24 q3)) _ (@Tropic.Lin.radd q6 q36 q19 _
                                                                                (Tropic.spot_intro q6 q36 2 q19 45 rfl rfl) q8 _ (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) q3 _ (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl)
                                                                                (@Tropic.Op.subRow q6 q3 q8)))
                                                                              have q86 := fun (q84 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q11 q22) (t_pos q2)
                                                                                (Tropic.Step.sign_cover _ _ q84)
                                                                              have q89 := fun (q87 : ¬Tropic.Good q6 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q11 q21) (HB.ell_pos q20)
                                                                                (Tropic.Step.sign_cover _ _ q87)
                                                                              have q90 := Tropic.Step.prod_sign q6 q22 q21 q23 rfl false false (Classical.byContradiction q86) (Classical.byContradiction q89)
                                                                              have q92 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 11 _ 45 rfl rfl) q29 _
                                                                                (@Tropic.spot_intro q6 q36 12 q29 45 rfl rfl) q27 _ (@Tropic.spot_intro q6 q36 13 q27 45 rfl rfl) (@Tropic.Op.subRow q6 q27 q29))) 2
                                                                              have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 14 _ 45 rfl rfl) q30 _
                                                                                (@Tropic.spot_intro q6 q36 15 q30 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 16 _ 45 rfl rfl) (@Tropic.Op.subRow q6 _ q30)) 2) _ (@Tropic.Lin.radd q6 q36 _ _
                                                                                (@Tropic.spot_intro q6 q36 17 _ 45 rfl rfl) q32 _ (@Tropic.spot_intro q6 q36 18 q32 45 rfl rfl) q31 _ (Tropic.spot_intro q6 q36 19 q31 45 rfl rfl)
                                                                                (@Tropic.Op.subRow q6 q31 q32))
                                                                              have q94 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 20 _ 45 rfl rfl) q27 _
                                                                                (@Tropic.spot_intro q6 q36 13 q27 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 16 _ 45 rfl rfl) (@Tropic.Op.subRow q6 _ q27))) 2
                                                                              have q95 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 21 _ 45 rfl rfl) q30 _
                                                                                (@Tropic.spot_intro q6 q36 15 q30 45 rfl rfl) q31 _ (Tropic.spot_intro q6 q36 19 q31 45 rfl rfl) (@Tropic.Op.subRow q6 q31 q30))) 2
                                                                              have q96 := Tropic.Op.scaleMul q6 2 q29 q34 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                              have q97 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q36 22 q34 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 12 q29 45 rfl rfl) _ _ q96
                                                                              have q98 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q36 23 q35 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 22 q34 45 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q36 18 q32 45 rfl rfl) (Tropic.Op.subRow q6 q32 q34)
                                                                              have q99 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q97) _ q98
                                                                              have q100 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q94 _ q95) _ q99
                                                                              have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93) _ q100
                                                                              have q102 := Tropic.spot_intro q6 q36 11 (Tropic.Op.sub q6 q27 q29) 45 rfl rfl
                                                                              have q103 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q27 q29) (@And.left _ _ w))
                                                                              have q104 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q102 q103) 2
                                                                              have q105 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q30) (@And.left _ _ (@And.right _ _ w)))
                                                                              have q106 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q6 q36 14 _ 45 rfl rfl) q105
                                                                              have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) q106 2
                                                                              have q108 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q101) _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q107)
                                                                              have q109 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q31 q32)) (Tropic.Op.eqSub q6 q31 q32) (@And.left _ _ (@And.right _ _ (@And.right _ _ w)))
                                                                              have q110 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q6 q36 17 _ 45 rfl rfl) (Tropic.Step.of_zero _ _ true q109)
                                                                              have q113 := fun (q111 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b q26) q27)) => Iff.mp (Tropic.Op.ltNot q6 q27 (HB.b q26)) (HB.lt q26) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q6 _ q27) (@Tropic.Step.sign_cover q6 _ q111))
                                                                              have q114 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q6 q36 20 _ 45 rfl rfl) (Classical.byContradiction q113)
                                                                              have q115 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 20)) q114 2
                                                                              have q116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) q110 _ q115
                                                                              have q119 := fun (q117 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q31 q30)) => Iff.mp (Tropic.Op.ltNot q6 q30 q31) (HB.lt q20) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q6 q31 q30) (@Tropic.Step.sign_cover q6 _ q117))
                                                                              have q120 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q6 q36 21 _ 45 rfl rfl) (Classical.byContradiction q119)
                                                                              have q121 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 21)) q120 2
                                                                              have q122 := @Iff.mp _ (Tropic.Good q6 true true q35) (Tropic.Op.leSub q6 q32 q34) (Params.b_le q28)
                                                                              have q123 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q6 q36 23 q35 45 rfl rfl) q122
                                                                              have q124 := Tropic.Lin.plus q6 q36 true q31 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 21)) 2) q121 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 45 23))) q123
                                                                              have q125 := Tropic.Lin.plus _ _ _ _ _ q108 _ (Tropic.Lin.plus _ _ _ _ _ q116 _ q124)
                                                                              have q127 := fun (q91 : ¬Tropic.Good q6 true false q31) => Tropic.Lin.finish q6 q36 true q31 false (Tropic.Pack.spot (Nat.pow 45 19))
                                                                                (Tropic.spot_intro q6 q36 19 q31 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 45 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot
                                                                                (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17))
                                                                                (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 45 16))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot
                                                                                (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                (Tropic.Pack.spot (Nat.pow 45 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 11)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) 2))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 20)) 2)) (Tropic.Pack.plus
                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 21)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))))) q125 0
                                                                                (@Tropic.checked q6 q36 _ 45 rfl rfl) q91
                                                                              have q128 := Iff.mpr (@Tropic.Step.inv_good q6 q31 _ rfl _ _) (Classical.byContradiction q127)
                                                                              have q129 := Tropic.Step.prod_sign q6 q23 (Tropic.Op.inv q6 q31) q24 (Tropic.Op.divRow q6 q23 q31) false false q90 q128
                                                                              have q130 := fun (q83 : Tropic.Promo q6 false q19 q24) => Tropic.Step.promo_sign _ _ _ _ q83 q129
                                                                              have q131 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 10 q24 45 rfl rfl) q130
                                                                              have q132 := Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.spot (Nat.pow 45 10)) q131
                                                                              have q133 := @Iff.mp _ (Tropic.Good q6 true true q25) (Tropic.Op.leSub q6 q24 q3) (@And.left _ _ (@nu_bounds q2))
                                                                              have q134 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q36 9 q25 45 rfl rfl) q133
                                                                              have q146 := fun (q1 : ¬Scale.Mod G q3) => have q72 := (fun (q4 : Tropic.Cmp q6 q7 q3 q8) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) q4 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) (Tropic.Mag.twoMark q6
                                                                                (Scale.v G)) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) _ (Tropic.Mag.plus _ _ _ _ q57 _ q68) :);
                                                                                have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 5 q17 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl) q1 q18 _
                                                                                (Tropic.Mag.plus _ _ _ _ q48 _ q69) q70 :); (Tropic.Mag.finish _ _ q71 :) :); have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) q72 :); have q79 := (fun (q73 : ¬Tropic.Cmp q6 q7 q3 q19) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                (Tropic.spot_intro q6 q36 2 q19 45 rfl rfl) q73 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 0)) q75 (Tropic.Pack.spot
                                                                                (Nat.pow 45 2)) q76 :); (Tropic.Lin.finish q6 q36 false q3 false (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) 0
                                                                                (@Tropic.checked q6 q36 _ 45 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                (Tropic.spot_intro q6 q36 1 q3 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 2 q19 45 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_z q6
                                                                                (Scale.v G) q3 q17 q1) (Tropic.Mag.rootMark q6 q7) :); have q140 := (fun (q137 : Tropic.Good q6 true false q19) => have q138 := (Tropic.Step.sign_zero _ _ q137
                                                                                (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 q8) (@And.right _ _ (@nu_bounds q2))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79)
                                                                                (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) q138 :) :); have q142 := (fun (q81 : ¬Tropic.Cmp q6 q7 q19 q8) =>
                                                                                have q135 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) q81 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 45 9))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q135 :); (Tropic.Lin.finish q6 q36 true q19 false (Tropic.Pack.spot
                                                                                (Nat.pow 45 2)) (Tropic.spot_intro q6 q36 2 q19 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.spot (Nat.pow 45 10)))
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))))
                                                                                (Tropic.Lin.plus _ _ _ _ _ q132 _ q136) 0 (@Tropic.checked q6 q36 _ 45 rfl rfl) q140 :) :); have q143 := (Tropic.Step.cmp_link _ _ _ _
                                                                                (Classical.byContradiction q79) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q17 q1) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                (Tropic.spot_intro q6 q36 2 q19 45 rfl rfl) _ _ (Tropic.spot_intro q6 q36 0 q8 45 rfl rfl) (Classical.byContradiction q142) q143 (Tropic.Mag.rootMark q6 q7) :);
                                                                                have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 45 rfl rfl) q72 q53 _
                                                                                (Tropic.Mag.plus _ _ _ _ q80 _ q144) (@Tropic.checked q6 q36 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :)
                                                                              exact Classical.byContradiction q146)),mul_add]
    linarith only [add _ _ _ (Carve.trim ..) w]
  intro x y i j k
  have t := hs.trim x y
  have h := Carve.trim s x y
  have q := quad h
  obtain ⟨l,r⟩ := Cell.trim ⟨i,j.le,k⟩ j
  rw [l,r] at q
  have u : G.res (s.trim x y).nu - G.res ((s.trim x y).mu / y) ≤
      G.res (s.t/s.a^3)*G.res ((y-x)^2) := by
    rw [← Scale.res_sub (by (set_option backward.isDefEq.respectTransparency false in
                             let qq2 := trim s x y
                             let qq3 := nu qq2
                             have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                             let qq7 := Tropic.Step.two qq6
                             let qq8 := mu qq2 / a qq2
                             let qq10 := I qq2
                             let qq11 := HB.a qq10
                             let qq12 := Tropic.Step.zero qq6
                             let qq13 := (a qq2)⁻¹
                             have qq14 := Tropic.Step.inv_good qq6 qq11 qq13 rfl false false
                             have qq18 := fun (qq9 : Tropic.Good qq6 false false qq11) => have qq15 := (Tropic.Step.of_zero qq6 qq13 true (Iff.mpr qq14 qq9) :); have qq16 := (Iff.mp
                               (Tropic.Step.inv_good qq6 qq11 qq13 rfl true true) qq15 :); (@Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq12 qq11) (HB.a_pos qq10) qq16 :)
                             let qq19 := Tropic.Step.one qq6
                             have qq20 := Tropic.Step.cmp_link qq6 (Scale.v G) qq11 qq19 (@And.left _ _ t) qq18
                             let qq21 := Tropic.Op.sub qq6 qq3 qq8
                             let qq22 := HB.ell qq10
                             let qq23 := Slot.t qq2
                             let qq24 := qq23 * ell qq2
                             let qq25 := mu qq2 / b qq2
                             let qq26 := Tropic.Op.sub qq6 qq25 qq3
                             let qq27 := Tropic.Op.sub qq6 y x
                             let qq28 := HB.b qq10
                             let qq29 : (Tropic.Basis qq6) := { base := 19, env := Tropic.fork qq6 8 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq8) fun h => qq3) (Tropic.fork qq6 2 (fun h => qq21) fun h =>
                                                                  Tropic.Op.sub qq6 qq19 qq22)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => qq22) fun h => qq19) (Tropic.fork qq6 6 (fun h => qq13) (Tropic.fork qq6 7 (fun h => qq23)
                                                                  fun h => qq24)))) (Tropic.fork qq6 12 (Tropic.fork qq6 10 (Tropic.fork qq6 9 (fun h => qq26) fun h => qq25) (Tropic.fork qq6 11 (fun h => qq27) fun h => x))
                               (Tropic.fork qq6 14 (Tropic.fork qq6 13 (fun h => y) fun h => Tropic.Op.sub qq6 qq11 x) (Tropic.fork qq6 15 (fun h => qq11) (Tropic.fork qq6 16 (fun h => Tropic.Op.sub qq6 qq28 y) fun h => qq28)))) }
                             have qq30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl)
                             have qq31 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq30)
                             have qq34 := fun (qq32 : Tropic.Good qq6 false false qq13) => @Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq12 qq11) (HB.a_pos qq10) (@Iff.mp _ _
                               (Tropic.Step.inv_good qq6 qq11 qq13 rfl true true) (@Tropic.Step.of_zero qq6 qq13 _ qq32))
                             have qq35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 6 qq13 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl) (And.left (@And.right _ _ t)) qq34 (Tropic.Mag.rootMark qq6 (Scale.v G))
                             have qq38 := fun (qq36 : Tropic.Good qq6 false false qq23) => @Iff.mp (0 < qq23) (¬Tropic.Good qq6 true true qq23) (Tropic.Op.ltNot qq6 qq12 qq23) (t_pos qq2) (Tropic.Step.of_zero qq6 qq23 true qq36)
                             have qq39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 7 qq23 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl) (And.right (@And.right _ _ t)) qq38 (Tropic.Mag.rootMark qq6
                               (Scale.v G))
                             have qq40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq31 2) _ (Tropic.Mag.plus _ _ _ _ qq35 _ qq39)
                             have qq43 := fun (qq41 : Tropic.Good qq6 false false qq22) => @Iff.mp (0 < qq22) (¬Tropic.Good qq6 true true qq22) (Tropic.Op.ltNot qq6 qq12 qq22) (HB.ell_pos qq10) (Tropic.Step.of_zero qq6 qq22 true qq41)
                             have qq44 := Tropic.Step.prod_nz qq6 qq23 qq22 qq24 rfl qq38 qq43
                             have qq45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 7 qq23 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 4 qq22 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 8 qq24 19 rfl rfl) rfl qq44
                             have qq46 := Tropic.Step.prod_nz qq6 qq24 qq13 qq8 (Tropic.Op.divRow qq6 qq24 qq11) qq44 qq34
                             have qq47 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 8 qq24 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 6 qq13 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl)
                               (Tropic.Op.divRow qq6 qq24 qq11) qq46
                             have qq48 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq45
                             have qq49 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq47
                             have qq52 := Tropic.Lin.ofZero _ _ true qq22 _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 3 _ 19 rfl rfl) qq22 _
                               (Tropic.spot_intro qq6 qq29 4 qq22 19 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl) (@Tropic.Op.subRow qq6 qq19 qq22)))
                             have qq56 := fun (qq54 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 qq19 qq22)) => @Iff.mp (qq22 < 1) _ (Tropic.Op.ltNot qq6 qq22 qq19) (ell_lt qq2) (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq19 qq22)
                               (@Tropic.Step.sign_cover qq6 _ qq54))
                             have qq57 := Tropic.Lin.ofGood _ _ _ qq22 _ _ _ (@Tropic.spot_intro qq6 qq29 3 _ 19 rfl rfl) (Classical.byContradiction qq56)
                             have qq60 := fun (qq51 : ¬Tropic.Cmp qq6 qq7 qq22 qq19) => have qq53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl) qq51 :); have qq58 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) qq53 (Tropic.Pack.spot (Nat.pow 19 3)) qq57 :);
                               (Tropic.Lin.finish qq6 qq29 true qq22 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro qq6 qq29 4 qq22 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                  (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ qq52 _ qq58) 0 (@Tropic.checked qq6 qq29 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq12 qq22) (HB.ell_pos qq10)) :)
                             have qq61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 4 qq22 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl) (Classical.byContradiction qq60) qq43 (Tropic.Mag.twoMark qq6
                               (Scale.v G))
                             have qq63 := Tropic.checked qq6 qq29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                             have qq67 := Tropic.Lin.ofZero _ _ false qq3 _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq21 _ (Tropic.spot_intro qq6 qq29 2 qq21 19 rfl rfl) qq8 _
                               (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq8)))
                             have qq75 := Tropic.Lin.ofZero _ _ true qq21 _ (@Tropic.Lin.rzPlus qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq26 _ (@Tropic.spot_intro qq6 qq29 9 qq26 19 rfl rfl) qq3 _
                               (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) qq25 _ (@Tropic.spot_intro qq6 qq29 10 qq25 19 rfl rfl) (@Tropic.Op.subRow qq6 qq25 qq3)) _ (@Tropic.Lin.radd qq6 qq29 qq21 _
                               (Tropic.spot_intro qq6 qq29 2 qq21 19 rfl rfl) qq8 _ (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq8)))
                             have qq79 := fun (qq77 : ¬Tropic.Good qq6 true false qq23) => @Iff.mp (0 < qq23) (¬Tropic.Good qq6 true true qq23) (Tropic.Op.ltNot qq6 qq12 qq23) (t_pos qq2) (Tropic.Step.sign_cover _ _ qq77)
                             have qq82 := fun (qq80 : ¬Tropic.Good qq6 true false qq22) => @Iff.mp (0 < qq22) (¬Tropic.Good qq6 true true qq22) (Tropic.Op.ltNot qq6 qq12 qq22) (HB.ell_pos qq10) (Tropic.Step.sign_cover _ _ qq80)
                             have qq83 := Tropic.Step.prod_sign qq6 qq23 qq22 qq24 rfl false false (Classical.byContradiction qq79) (Classical.byContradiction qq82)
                             let qq85 := Tropic.Op.inv qq6 qq28
                             have qq86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 14 _ 19 rfl rfl) x _ (@Tropic.spot_intro qq6 qq29 12 x 19 rfl rfl) qq11 _
                               (@Tropic.spot_intro qq6 qq29 15 qq11 19 rfl rfl) (@Tropic.Op.subRow qq6 qq11 x)) _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 16 _ 19 rfl rfl) y _
                               (@Tropic.spot_intro qq6 qq29 13 y 19 rfl rfl) qq28 _ (@Tropic.spot_intro qq6 qq29 17 qq28 19 rfl rfl) (@Tropic.Op.subRow qq6 qq28 y)))
                             have qq87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq27 _ (Tropic.spot_intro qq6 qq29 11 qq27 19 rfl rfl) x _ (@Tropic.spot_intro qq6 qq29 12 x 19 rfl rfl) y _
                               (@Tropic.spot_intro qq6 qq29 13 y 19 rfl rfl) (@Tropic.Op.subRow qq6 y x))) _ qq86
                             have qq88 := Tropic.Step.inv_good qq6 qq11 qq13 rfl true false
                             have qq91 := fun (qq89 : ¬Tropic.Good qq6 true false qq13) => @Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq12 qq11) (HB.a_pos qq10) (@Iff.mp _ _
                               (Tropic.Step.inv_good qq6 qq11 qq13 rfl true true) (@Tropic.Step.sign_cover qq6 qq13 qq89))
                             have qq92 := Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (Tropic.spot_intro qq6 qq29 15 qq11 19 rfl rfl) (Iff.mp qq88 (Classical.byContradiction qq91))
                             have qq93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq27 _ qq87) (Tropic.Pack.spot (Nat.pow 19 15)) qq92
                             have qq96 := Tropic.spot_intro qq6 qq29 14 (Tropic.Op.sub qq6 qq11 x) 19 rfl rfl
                             have qq97 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq11 x) l)
                             have qq98 := Tropic.spot_intro qq6 qq29 16 (Tropic.Op.sub qq6 qq28 y) 19 rfl rfl
                             have qq99 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq28 y) r)
                             have qq100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq96 qq97) (Tropic.Pack.spot (Nat.pow 19 16))
                               (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq98 qq99)
                             have qq104 := fun (qq102 : Tropic.Good qq6 true true qq27) => Iff.mp (Tropic.Op.ltNot qq6 x y) j (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 y x) qq102)
                             have qq106 := fun (qq84 : ¬Tropic.Good qq6 true false qq85) => have qq94 := (Iff.mp (Tropic.Step.inv_good qq6 qq28 qq85 rfl true true) (Tropic.Step.sign_cover _ _ qq84) :);
                               have qq95 := (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (Tropic.spot_intro qq6 qq29 17 qq28 19 rfl rfl) qq94 :); have qq101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 19 17))) qq95 _ qq100 :); (Tropic.Lin.finish qq6 qq29 true qq27 true (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro qq6 qq29 11 qq27 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 12)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot
                                                                     (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))))) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Lin.plus _ _ _ _ _ qq93 _ qq101) 0
                                                                     (@Tropic.checked qq6 qq29 _ 19 rfl rfl) qq104 :)
                             have qq107 := Tropic.Step.prod_sign qq6 qq24 qq85 qq25 (Tropic.Op.divRow qq6 qq24 qq28) false false qq83 (Classical.byContradiction qq106)
                             have qq108 := fun (qq76 : Tropic.Promo qq6 false qq21 qq25) => Tropic.Step.promo_sign _ _ _ _ qq76 qq107
                             have qq109 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 10 qq25 19 rfl rfl) qq108
                             have qq110 := Tropic.Lin.plus _ _ _ _ _ qq75 (Tropic.Pack.spot (Nat.pow 19 10)) qq109
                             have qq111 := @Iff.mp _ (Tropic.Good qq6 true true qq26) (Tropic.Op.leSub qq6 qq25 qq3) (@And.left _ _ (@nu_bounds qq2))
                             have qq112 := Tropic.Lin.ofGood _ _ _ qq21 _ _ _ (Tropic.spot_intro qq6 qq29 9 qq26 19 rfl rfl) qq111
                             have qq124 := fun (qq1 : ¬Scale.Mod G qq3) => have qq65 := (fun (qq4 : Tropic.Cmp qq6 qq7 qq3 qq8) => have qq50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) _ _
                               (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl) qq4 (Tropic.Step.cmp_z qq6 (Scale.v G) qq3 qq19 qq1) (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq62 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.plus _ _ _ _ qq48 _ qq49) _ (Tropic.Mag.plus _ _ _ _ qq50 _ qq61) :); have qq64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 5 qq19 19 rfl rfl) _ _
                               (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) qq1 qq20 _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq62) qq63 :); (Tropic.Mag.finish _ _ qq64 :) :); have qq68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl) qq65 :); have qq72 := (fun (qq66 : ¬Tropic.Cmp qq6 qq7 qq3 qq21) => have qq69 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro qq6 qq29 2 qq21 19 rfl rfl) qq66 :); have qq70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) qq68 (Tropic.Pack.spot (Nat.pow 19 2)) qq69 :);
                               (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq67 _ qq70) 0 (@Tropic.checked qq6 qq29 _ 19 rfl rfl) (Tropic.Step.cmp_z qq6
                               (Scale.v G) qq3 qq19 qq1) :) :); have qq73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 1 qq3 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 2 qq21 19 rfl rfl) (Classical.byContradiction qq72)
                               (Tropic.Step.cmp_z qq6 (Scale.v G) qq3 qq19 qq1) (Tropic.Mag.rootMark qq6 qq7) :); have qq118 := (fun (qq115 : Tropic.Good qq6 true false qq21) => have qq116 := (Tropic.Step.sign_zero _ _ qq115 (@Iff.mp _ _
                               (@Tropic.Op.leSub qq6 qq3 qq8) (@And.right _ _ (@nu_bounds qq2))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) (Tropic.Step.cmp_z qq6 (Scale.v G) qq3 qq19 qq1) qq116 :) :);
                               have qq120 := (fun (qq74 : ¬Tropic.Cmp qq6 qq7 qq21 qq8) => have qq113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl) qq74 :); have qq114 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) qq112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) qq113 :); (Tropic.Lin.finish qq6 qq29 true qq21 false (Tropic.Pack.spot (Nat.pow 19 2))
                               (Tropic.spot_intro qq6 qq29 2 qq21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 19 1))))) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                               (Tropic.Lin.plus _ _ _ _ _ qq110 _ qq114) 0 (@Tropic.checked qq6 qq29 _ 19 rfl rfl) qq118 :) :); have qq121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) (Tropic.Step.cmp_z qq6
                               (Scale.v G) qq3 qq19 qq1) :); have qq122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 2 qq21 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 qq8 19 rfl rfl) (Classical.byContradiction qq120) qq121
                               (Tropic.Mag.rootMark qq6 qq7) :); have qq123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qq3 19 rfl rfl) qq65 qq46 _
                               (Tropic.Mag.plus _ _ _ _ qq73 _ qq122) (@Tropic.checked qq6 qq29 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq123 :)
                             exact Classical.byContradiction qq124)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let qq2 := trim s x y
                                                                          have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                          let qq6 := I qq2
                                                                          let qq7 := HB.a qq6
                                                                          let qq8 := Tropic.Step.zero qq5
                                                                          let qq9 := (a qq2)⁻¹
                                                                          have qq13 := fun (qq3 : Tropic.Good qq5 false false qq7) => have qq10 := (Iff.mpr (Tropic.Step.inv_good qq5 qq7 qq9 rfl false false) qq3 :); have qq11 := (Iff.mp
                                                                            (Tropic.Step.inv_good qq5 qq7 qq9 rfl true true) (Tropic.Step.of_zero qq5 qq9 true qq10) :);
                                                                            (@Iff.mp (0 < qq7) (¬Tropic.Good qq5 true true qq7) (Tropic.Op.ltNot qq5 qq8 qq7) (HB.a_pos qq6) qq11 :)
                                                                          let qq14 := Tropic.Step.one qq5
                                                                          have qq15 := Tropic.Step.cmp_link qq5 (Scale.v G) qq7 qq14 (@And.left _ _ t) qq13
                                                                          let qq16 := Slot.t qq2
                                                                          let qq17 := HB.ell qq6
                                                                          have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let qq19 := Tropic.Op.sub qq5 (HB.b qq6) (2 * a qq2)
                                                                          let qq20 : (Tropic.Basis qq5) := { base := 29, env := Tropic.fork qq5 9 (Tropic.fork qq5 4 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq14) fun h => mu qq2 / y)
                                                                                                               (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 (Scale.v G)) (Tropic.fork qq5 3 (fun h => Scale.v G) fun h => qq16)))
                                                                                                               (Tropic.fork qq5 6 (Tropic.fork qq5 5 (fun h => qq17) fun h => qq16 * ell qq2) (Tropic.fork qq5 7 (fun h => y) (Tropic.fork qq5 8
                                                                                                               (fun h => Tropic.Op.inv qq5 y) fun h => qq7)))) (Tropic.fork qq5 14 (Tropic.fork qq5 11 (Tropic.fork qq5 10 (fun h => qq9)
                                                                            fun h => 2) (Tropic.fork qq5 12 (fun h => Tropic.Op.sub qq5 2 (Scale.v G)) (Tropic.fork qq5 13 (fun h => Tropic.Op.sub qq5 qq14 qq17) fun h => Tropic.Op.sub qq5
                                                                            (HB.b qq6) y))) (Tropic.fork qq5 17 (Tropic.fork qq5 15 (fun h => HB.b qq6) (Tropic.fork qq5 16 (fun h => 2 * a qq2) fun h => qq19)) (Tropic.fork qq5 18 (fun h =>
                                                                            Tropic.Op.sub qq5 y x) (Tropic.fork qq5 19 (fun h => x) fun h => Tropic.Op.sub qq5 qq7 x)))) }
                                                                          have qq21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq20 0 qq14 29 rfl rfl)
                                                                          have qq22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq21)
                                                                          have qq23 := Tropic.spot_intro qq5 qq20 2 (Tropic.Step.cost qq5 (Scale.v G)) 29 rfl rfl
                                                                          have qq24 := Tropic.Mag.marked _ _ _ _ _ qq23 (Tropic.Mag.rootMark qq5 (Scale.v G))
                                                                          have qq25 := Tropic.spot_intro qq5 qq20 3 (Scale.v G) 29 rfl rfl
                                                                          have qq27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq5 qq20 11 2 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 0 qq14 29 rfl rfl) _ _ (Tropic.Op.castRow qq5 2)
                                                                          have qq28 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq5 qq20 _ (@Tropic.Lin.radd qq5 qq20 _ _ (@Tropic.spot_intro qq5 qq20 13 _ 29 rfl rfl) qq17 _
                                                                            (Tropic.spot_intro qq5 qq20 5 qq17 29 rfl rfl) qq14 _ (Tropic.spot_intro qq5 qq20 0 qq14 29 rfl rfl) (@Tropic.Op.subRow qq5 qq14 qq17))) 2
                                                                          have qq29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq20 _ _ (@Tropic.spot_intro qq5 qq20 12 _ 29 rfl rfl) _ _ qq25 _ _
                                                                            (Tropic.spot_intro qq5 qq20 11 2 29 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _ qq28
                                                                          have qq30 := Tropic.Lin.ofZero _ _ true qq17 _ (Tropic.Lin.rzPlus _ _ _ qq27 _ qq29)
                                                                          have qq34 := fun (qq32 : ¬Tropic.Good qq5 true false (Tropic.Op.sub qq5 qq14 qq17)) => @Iff.mp (qq17 < 1) _ (Tropic.Op.ltNot qq5 qq17 qq14) (ell_lt qq2) (@Iff.mpr _ _
                                                                            (@Tropic.Op.leSub qq5 qq14 qq17) (@Tropic.Step.sign_cover qq5 _ qq32))
                                                                          have qq35 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (@Tropic.spot_intro qq5 qq20 13 _ 29 rfl rfl) (Classical.byContradiction qq34)
                                                                          have qq36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 13)) qq35 2
                                                                          have qq37 := Tropic.spot_intro qq5 qq20 12 (Tropic.Op.sub qq5 2 (Scale.v G)) 29 rfl rfl
                                                                          have qq38 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 2 (Scale.v G))) (Tropic.Op.leSub qq5 2 (Scale.v G)) (Scale.two_le G)
                                                                          have qq39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq37 qq38) _ qq36
                                                                          have qq41 := fun (qq26 : ¬Tropic.Promo qq5 true qq17 (Scale.v G)) => have qq31 := (Tropic.Lin.plus _ _ _ _ _ qq30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq25 qq26) :);
                                                                            (Tropic.Lin.finish qq5 qq20 true qq17 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro qq5 qq20 5 qq17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                               (Nat.pow 29 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 3)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 13)) 2)))
                                                                               (Tropic.Lin.plus _ _ _ _ _ qq31 _ qq39) 1 (@Tropic.checked qq5 qq20 _ 29 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq5 qq8 qq17) (@HB.ell_pos qq6)) :)
                                                                          have qq42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq41)
                                                                          have qq45 := fun (qq43 : Tropic.Good qq5 false false qq17) => @Iff.mp (0 < qq17) (¬Tropic.Good qq5 true true qq17) (Tropic.Op.ltNot qq5 qq8 qq17) (HB.ell_pos qq6)
                                                                            (Tropic.Step.of_zero qq5 qq17 true qq43)
                                                                          let qq46 := Tropic.Step.two qq5
                                                                          have qq47 := Tropic.Mag.weak _ _ _ qq46 _ _ qq25 _ _ qq23 (Tropic.Step.cost_lb qq5 (Scale.v G)) (Tropic.Step.cmp_link _ qq46 _ _ qq42 qq45) (Tropic.Mag.twoMark qq5
                                                                            (Scale.v G))
                                                                          have qq50 := fun (qq48 : Tropic.Good qq5 false false qq16) => @Iff.mp (0 < qq16) (¬Tropic.Good qq5 true true qq16) (Tropic.Op.ltNot qq5 qq8 qq16) (t_pos qq2)
                                                                            (Tropic.Step.of_zero qq5 qq16 true qq48)
                                                                          have qq51 := Tropic.Step.prod_nz qq5 qq16 qq17 (qq16 * ell qq2) rfl qq50 qq45
                                                                          have qq52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq5 qq20 4 qq16 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 5 qq17 29 rfl rfl) _ _
                                                                            (@Tropic.spot_intro qq5 qq20 6 _ 29 rfl rfl) rfl qq51
                                                                          have qq53 := Tropic.spot_intro qq5 qq20 8 (Tropic.Op.inv qq5 y) 29 rfl rfl
                                                                          have qq55 := Tropic.Step.inv_good qq5 y (Tropic.Op.inv qq5 y) rfl false false
                                                                          have qq61 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq52
                                                                          have qq64 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 10 qq9 29 rfl rfl) rfl qq13
                                                                          have qq67 := fun (qq65 : Tropic.Good qq5 false false qq9) => @Iff.mp (0 < qq7) (¬Tropic.Good qq5 true true qq7) (Tropic.Op.ltNot qq5 qq8 qq7) (HB.a_pos qq6)
                                                                            (@Iff.mp _ _ (Tropic.Step.inv_good qq5 qq7 qq9 rfl true true) (@Tropic.Step.of_zero qq5 qq9 _ qq65))
                                                                          have qq68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq20 10 qq9 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 0 qq14 29 rfl rfl) (And.left
                                                                            (@And.right _ _ t)) qq67 (Tropic.Mag.rootMark qq5 (Scale.v G))
                                                                          have qq69 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq64
                                                                          have qq71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq20 4 qq16 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 0 qq14 29 rfl rfl) (And.right
                                                                            (@And.right _ _ t)) qq50 (Tropic.Mag.rootMark qq5 (Scale.v G))
                                                                          have qq72 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq5 qq20 5 qq17 29 rfl rfl) _ _ qq25 qq42 qq45 (Tropic.Mag.twoMark qq5 (Scale.v G))
                                                                          have qq75 := Tropic.spot_intro qq5 qq20 16 (2 * a qq2) 29 rfl rfl
                                                                          have qq76 := Tropic.Op.scaleMul qq5 2 qq7 (2 * a qq2) 1 2 rfl (Tropic.Op.castRow qq5 2)
                                                                          have qq77 := Tropic.Lin.rscale _ _ _ _ qq75 _ _ (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl) _ _ qq76
                                                                          have qq78 := Tropic.Lin.rzPlus _ _ _ qq77 _ (@Tropic.Lin.rzNeg qq5 qq20 _ (@Tropic.Lin.radd qq5 qq20 qq19 _
                                                                            (Tropic.spot_intro qq5 qq20 17 qq19 29 rfl rfl) _ _ qq75 _ _ (@Tropic.spot_intro qq5 qq20 15 _ 29 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
                                                                          have qq79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq20 _ _ (@Tropic.spot_intro qq5 qq20 14 _ 29 rfl rfl) y _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) _ _
                                                                            (@Tropic.spot_intro qq5 qq20 15 _ 29 rfl rfl) (@Tropic.Op.subRow qq5 _ y)) _ qq78
                                                                          have qq84 := Tropic.spot_intro qq5 qq20 14 (Tropic.Op.sub qq5 (HB.b qq6) y) 29 rfl rfl
                                                                          have qq85 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ y) r)
                                                                          have qq92 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq5 qq20 _ (@Tropic.Lin.radd qq5 qq20 _ _ (@Tropic.spot_intro qq5 qq20 18 _ 29 rfl rfl) x _
                                                                            (@Tropic.spot_intro qq5 qq20 19 x 29 rfl rfl) y _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) (@Tropic.Op.subRow qq5 y x))) 2
                                                                          have qq93 := Tropic.Lin.rzPlus _ _ _ qq92 _ (@Tropic.Lin.rzTimes qq5 qq20 _ (@Tropic.Lin.radd qq5 qq20 _ _ (@Tropic.spot_intro qq5 qq20 20 _ 29 rfl rfl) x _
                                                                            (@Tropic.spot_intro qq5 qq20 19 x 29 rfl rfl) qq7 _ (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl) (@Tropic.Op.subRow qq5 qq7 x)) 2)
                                                                          have qq94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq20 _ (@Tropic.Lin.radd qq5 qq20 _ _ qq84 y _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) _ _
                                                                            (@Tropic.spot_intro qq5 qq20 15 _ 29 rfl rfl) (@Tropic.Op.subRow qq5 _ y))) _ (@Tropic.Lin.rzPlus qq5 qq20 _ (@Tropic.Lin.rzNeg qq5 qq20 _ qq77) _
                                                                            (@Tropic.Lin.radd qq5 qq20 qq19 _ (Tropic.spot_intro qq5 qq20 17 qq19 29 rfl rfl) _ _ qq75 _ _ (@Tropic.spot_intro qq5 qq20 15 _ 29 rfl rfl)
                                                                            (@Tropic.Op.subRow qq5 _ _)))
                                                                          have qq95 := Tropic.Lin.ofZero _ _ true qq19 _ (Tropic.Lin.rzPlus _ _ _ qq93 _ qq94)
                                                                          have qq98 := Tropic.spot_intro qq5 qq20 18 (Tropic.Op.sub qq5 y x) 29 rfl rfl
                                                                          have qq101 := fun (qq99 : ¬Tropic.Good qq5 true false (Tropic.Op.sub qq5 y x)) => Iff.mp (Tropic.Op.ltNot qq5 x y) j (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 y x)
                                                                            (@Tropic.Step.sign_cover qq5 _ qq99))
                                                                          have qq102 := Tropic.Lin.ofGood _ _ _ qq19 _ _ _ qq98 (Classical.byContradiction qq101)
                                                                          have qq103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) qq102 2
                                                                          have qq104 := Tropic.spot_intro qq5 qq20 20 (Tropic.Op.sub qq5 qq7 x) 29 rfl rfl
                                                                          have qq105 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq7 x) l)
                                                                          have qq106 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ qq104 qq105) 2
                                                                          have qq107 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ y) r)
                                                                          have qq108 := Tropic.Lin.plus _ _ _ _ _ qq106 (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ qq84 qq107)
                                                                          have qq123 := Tropic.spot_intro qq5 qq20 1 (mu qq2 / y) 29 rfl rfl
                                                                          have qq124 := Tropic.checked qq5 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 29 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))))) 29 rfl rfl
                                                                          have qq126 := fun (qq1 : ¬Scale.Mod G (mu qq2 / y)) => have qq58 := (fun (qq54 : Tropic.Good qq5 false false y) => have qq56 := (Tropic.Step.prod_right _
                                                                            (qq16 * ell qq2) _ (mu qq2 / y) (Tropic.Op.divRow qq5 (qq16 * ell qq2) y) (Iff.mpr qq55 qq54) :); (Tropic.Step.cmp_z qq5 (Scale.v G)
                                                                            (mu qq2 / y) qq14 qq1 qq56 :) :); have qq59 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) _ _ qq53 rfl qq58 :);
                                                                            have qq60 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq59) :); have qq62 := (Tropic.Mag.plus _ _ _ _ qq47 _
                                                                            (Tropic.Mag.plus _ _ _ _ qq61 _ qq60) :); have qq63 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq24) _ qq62 :);
                                                                            have qq70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq20 _ _ (@Tropic.Mag.ofMul qq5 qq20 _ _ (@Tropic.spot_intro qq5 qq20 6 _ 29 rfl rfl) _ _ qq53 _ _
                                                                            (@Tropic.spot_intro qq5 qq20 1 _ 29 rfl rfl) (Tropic.Op.divRow qq5 (qq16 * ell qq2) y) (@Tropic.Step.cmp_z qq5 _ _ qq14 qq1))) _
                                                                            (Tropic.Mag.plus _ _ _ _ qq69 _ qq68) :); have qq119 := (fun (qq73 : ¬Tropic.Cmp qq5 qq46 qq7 y) => have qq81 := (fun (qq80 : Tropic.Promo qq5 true qq7 y) => qq73
                                                                            (Tropic.Step.promo_cmp _ _ _ _ qq80) :); have qq82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) qq81 :);
                                                                            have qq83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq79) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) qq82 :); have qq89 := (fun
                                                                            (qq74 : ¬Tropic.Cmp qq5 qq46 qq7 qq19) => have qq86 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq5 qq20 17 qq19 29 rfl rfl) qq74 :);
                                                                            have qq87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq84 qq85) (Tropic.Pack.spot
                                                                            (Nat.pow 29 17)) qq86 :); (Tropic.Lin.finish qq5 qq20 true qq7 true (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl)
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 7)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 16)) 1)
                                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 9)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17))
                                                                            (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.spot (Nat.pow 29 17)))) (Tropic.Lin.plus _ _ _ _ _ qq83 _ qq87) 1
                                                                            (@Tropic.checked qq5 qq20 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq5 qq8 qq7) (HB.a_pos qq6)) :) :); have qq90 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                            (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 17 qq19 29 rfl rfl) (Classical.byContradiction qq89) qq13
                                                                            (Tropic.Mag.rootMark qq5 qq46) :); have qq113 := (fun (qq110 : Tropic.Good qq5 true false qq19) => have qq111 := (Tropic.Step.sign_zero _ _ qq110 (@Iff.mp _ _
                                                                            (@Tropic.Op.leSub qq5 _ _) (@Params.b_le qq2)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq89) qq13 qq111 :) :); have qq115 := (fun
                                                                            (qq91 : ¬Tropic.Cmp qq5 qq46 qq19 y) => have qq96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) qq91 :);
                                                                            have qq97 := (Tropic.Lin.plus _ _ _ _ _ qq95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) qq96 :); have qq109 := (Tropic.Lin.plus _ _ _ _ _ qq97 _
                                                                            (Tropic.Lin.plus _ _ _ _ _ qq103 _ qq108) :); (Tropic.Lin.finish qq5 qq20 true qq19 false (Tropic.Pack.spot (Nat.pow 29 17))
                                                                            (Tropic.spot_intro qq5 qq20 17 qq19 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) 2)
                                                                            (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 29 9)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 7)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 29 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 18)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 29 20))) 2) (Tropic.Pack.spot (Nat.pow 29 14))))) qq109 0 (@Tropic.checked qq5 qq20 _ 29 rfl rfl) qq113 :) :); have qq116 := (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction qq89) qq13 :); have qq117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq20 17 qq19 29 rfl rfl) _ _
                                                                            (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) (Classical.byContradiction qq115) qq116 (Tropic.Mag.rootMark qq5 qq46) :);
                                                                            have qq118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl) qq73 qq58 _
                                                                            (Tropic.Mag.plus _ _ _ _ qq90 _ qq117) (@Tropic.checked qq5 qq20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq118 :) :); have qq120 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                            (Tropic.spot_intro qq5 qq20 9 qq7 29 rfl rfl) _ _ (Tropic.spot_intro qq5 qq20 7 y 29 rfl rfl) (Classical.byContradiction qq119) qq13 (Tropic.Mag.twoMark qq5
                                                                            (Scale.v G)) :); have qq121 := (Tropic.Mag.plus _ _ _ _ qq71 _ (Tropic.Mag.plus _ _ _ _ qq72 _ qq120) :); have qq122 := (Tropic.Mag.plus _ _ _ _ qq63 _
                                                                            (Tropic.Mag.plus _ _ _ _ qq70 _ qq121) :); have qq125 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                            (Tropic.spot_intro qq5 qq20 0 qq14 29 rfl rfl) _ _ qq123 qq1 qq15 _ qq122 qq124 :); (Tropic.Mag.finish _ _ qq125 :)
                                                                          exact Classical.byContradiction qq126)),← Scale.res_mul (by 
                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                 let qq2 := a s ^ 3
                                                                 let qq3 := Slot.t s / qq2
                                                                 have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                                 let qq7 := HB.a (I (trim s x y))
                                                                 let qq8 := Tropic.Step.zero qq6
                                                                 let qq9 := (a (trim s x y))⁻¹
                                                                 have qq13 := fun (qq4 : Tropic.Good qq6 false false qq7) => have qq10 := (Iff.mpr (Tropic.Step.inv_good qq6 qq7 qq9 rfl false false) qq4 :); have qq11 := (Iff.mp
                                                                   (Tropic.Step.inv_good qq6 qq7 qq9 rfl true true) (Tropic.Step.of_zero qq6 qq9 true qq10) :);
                                                                   (@Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq8 qq7) (HB.a_pos (I (trim s x y))) qq11 :)
                                                                 let qq14 := Tropic.Step.one qq6
                                                                 have qq15 := Tropic.Step.cmp_link qq6 (Scale.v G) qq7 qq14 (@And.left _ _ t) qq13
                                                                 let qq16 := HB.a (I s)
                                                                 let qq17 := Tropic.Op.inv qq6 qq2
                                                                 let qq18 : (Tropic.Basis qq6) := { base := 29, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq3) fun h => qq16)) (Tropic.fork qq6 4
                                                                   (Tropic.fork qq6 3 (fun h => qq2) fun h => qq17) (Tropic.fork qq6 5 (fun h => Slot.t s) fun h => (a s)⁻¹)) }
                                                                 have qq19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq18 0 qq14 29 rfl rfl)
                                                                 have qq20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq19)
                                                                 have qq22 := Tropic.Step.inv_good qq6 qq2 qq17 rfl false false
                                                                 have qq27 := fun (qq21 : Tropic.Good qq6 false false qq16) => have qq23 := (@Iff.mpr (Tropic.Good qq6 false false qq2) (Tropic.Good qq6 false false qq16)
                                                                   (Tropic.Step.pow_zero_link qq6 qq16 qq2 2 rfl) qq21 :); have qq24 := (Iff.mp (Tropic.Step.inv_good qq6 qq2 qq17 rfl true true) (Tropic.Step.of_zero _ _ true
                                                                   (Iff.mpr qq22 qq23)) :); have qq25 := (Iff.mp (Tropic.Step.pow_odd qq6 qq16 qq2 1 rfl true) qq24 :);
                                                                   (@Iff.mp (0 < qq16) (¬Tropic.Good qq6 true true qq16) (Tropic.Op.ltNot qq6 qq8 qq16) (HB.a_pos (I s)) qq25 :)
                                                                 have qq28 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq6 qq18 2 qq16 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq18 3 qq2 29 rfl rfl) _ (@Eq.refl (NSA.Obj.El
                                                                   (fixed ℝ)) qq2) qq27
                                                                 have qq29 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq28)
                                                                 have qq33 := fun (qq30 : Tropic.Good qq6 false false qq2) => have qq31 := (Iff.mp (Tropic.Step.pow_odd qq6 qq16 qq2 1 rfl true) (@Iff.mp _ _
                                                                   (Tropic.Step.inv_good qq6 qq2 qq17 rfl true true) (@Tropic.Step.of_zero qq6 qq17 _ (@Iff.mpr _ _ qq22 qq30))) :);
                                                                   (@Iff.mp (0 < qq16) (¬Tropic.Good qq6 true true qq16) (Tropic.Op.ltNot qq6 qq8 qq16) (HB.a_pos (I s)) qq31 :)
                                                                 have qq34 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq18 3 qq2 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq18 4 qq17 29 rfl rfl) rfl qq33
                                                                 have qq35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq34)
                                                                 have qq36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq20 3) _ (Tropic.Mag.plus _ _ _ _ qq29 _ qq35)
                                                                 have qq37 := Tropic.spot_intro qq6 qq18 5 (Slot.t s) 29 rfl rfl
                                                                 have qq40 := fun (qq38 : Tropic.Good qq6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq8 (Slot.t s))
                                                                   (t_pos s) (Tropic.Step.of_zero qq6 (Slot.t s) true qq38)
                                                                 have qq43 := fun (qq41 : Tropic.Good qq6 false false qq17) => @Iff.mp (0 < qq16) (¬Tropic.Good qq6 true true qq16) (Tropic.Op.ltNot qq6 qq8 qq16) (HB.a_pos (I s)) (@Iff.mp _ _
                                                                   (Tropic.Step.pow_odd qq6 qq16 qq2 1 rfl true) (@Iff.mp _ _ (Tropic.Step.inv_good qq6 qq2 qq17 rfl true true) (@Tropic.Step.of_zero qq6 qq17 _ qq41)))
                                                                 have qq44 := Tropic.Step.prod_nz qq6 (Slot.t s) qq17 qq3 (Tropic.Op.divRow qq6 (Slot.t s) qq2) qq40 qq43
                                                                 have qq45 := Tropic.Mag.ofMul qq6 qq18 (Slot.t s) (Tropic.Pack.spot (Nat.pow 29 5)) qq37 qq17 (Tropic.Pack.spot (Nat.pow 29 4))
                                                                   (Tropic.spot_intro qq6 qq18 4 qq17 29 rfl rfl) qq3 (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro qq6 qq18 1 qq3 29 rfl rfl) (Tropic.Op.divRow qq6 (Slot.t s) qq2) qq44
                                                                 have qq46 := Tropic.spot_intro qq6 qq18 6 ((a s)⁻¹) 29 rfl rfl
                                                                 have qq47 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq18 2 qq16 29 rfl rfl) _ _ qq46 rfl qq27
                                                                 have qq48 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq47
                                                                 have qq49 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq45
                                                                 have qq50 := Tropic.Mag.times _ _ _ _ qq48 3
                                                                 have qq56 := fun (qq51 : Tropic.Good qq6 false false (a s)⁻¹) => have qq52 := (Iff.mpr qq22 (@Iff.mpr _ _ (Tropic.Step.pow_zero_link qq6 qq16 qq2 2 rfl) (@Iff.mp _ _
                                                                   (@Tropic.Step.inv_good qq6 qq16 _ rfl _ _) qq51)) :); have qq53 := (Iff.mp (Tropic.Step.inv_good qq6 qq2 qq17 rfl true true) (Tropic.Step.of_zero _ _ true qq52) :);
                                                                   have qq54 := (Iff.mp (Tropic.Step.pow_odd qq6 qq16 qq2 1 rfl true) qq53 :);
                                                                   (@Iff.mp (0 < qq16) (¬Tropic.Good qq6 true true qq16) (Tropic.Op.ltNot qq6 qq8 qq16) (HB.a_pos (I s)) qq54 :)
                                                                 have qq57 := Tropic.Mag.weak _ _ _ _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq18 0 qq14 29 rfl rfl) (And.left (@And.right _ _ hs)) qq56 (Tropic.Mag.rootMark qq6 (Scale.v G))
                                                                 have qq58 := Tropic.Mag.weak _ _ _ _ _ _ qq37 _ _ (Tropic.spot_intro qq6 qq18 0 qq14 29 rfl rfl) (And.right (@And.right _ _ hs)) qq40 (Tropic.Mag.rootMark qq6 (Scale.v G))
                                                                 have qq59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq57 3) _ qq58
                                                                 have qq60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq50) _ qq59
                                                                 have qq61 := Tropic.checked qq6 qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
                                                                   (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
                                                                   (Tropic.Pack.spot (Nat.pow 29 6))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 29 6)))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))))))) 29 rfl rfl
                                                                 have qq63 := fun (qq1 : ¬Scale.Mod G qq3) => have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq18 0 qq14 29 rfl rfl) _ _
                                                                   (Tropic.spot_intro qq6 qq18 1 qq3 29 rfl rfl) qq1 qq15 _ (Tropic.Mag.plus _ _ _ _ qq36 _ qq60) qq61 :); (Tropic.Mag.finish _ _ qq62 :)
                                                                 exact Classical.byContradiction qq63)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                             let qq2 := y - x
                                                                                                             let qq3 := qq2 ^ 2
                                                                                                             have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                             let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                                                                                             let qq7 := HB.a (I (trim s x y))
                                                                                                             let qq8 := Tropic.Step.zero qq6
                                                                                                             let qq9 := (a (trim s x y))⁻¹
                                                                                                             have qq13 := fun (qq4 : Tropic.Good qq6 false false qq7) => have qq10 := (Iff.mpr
                                                                                                               (Tropic.Step.inv_good qq6 qq7 qq9 rfl false false) qq4 :); have qq11 := (Iff.mp (Tropic.Step.inv_good qq6 qq7 qq9 rfl true true)
                                                                                                               (Tropic.Step.of_zero qq6 qq9 true qq10) :);
                                                                                                               (@Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq8 qq7) (HB.a_pos (I (trim s x y))) qq11 :)
                                                                                                             let qq14 := Tropic.Step.one qq6
                                                                                                             have qq15 := Tropic.Step.cmp_link qq6 (Scale.v G) qq7 qq14 (@And.left _ _ t) qq13
                                                                                                             let qq16 := HB.a (I s)
                                                                                                             let qq17 := Tropic.Op.sub qq6 qq16 x
                                                                                                             let qq18 := Tropic.Op.sub qq6 y (HB.b (I s))
                                                                                                             have qq19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                             let qq20 := 2 * a s
                                                                                                             let qq21 := Tropic.Op.sub qq6 (HB.b (I s)) qq20
                                                                                                             let qq22 : (Tropic.Basis qq6) := { base := 21, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq14)
                                                                                                                                                  fun h => qq3) (Tropic.fork qq6 2 (fun h => qq2) (Tropic.fork qq6 3 (fun h => qq16) fun h =>
                                                                                                                                                  x))) (Tropic.fork qq6 7 (Tropic.fork qq6 5 (fun h => y) (Tropic.fork qq6 6 (fun h => qq17)
                                                                                                               fun h => qq18)) (Tropic.fork qq6 8 (fun h => HB.b (I s)) (Tropic.fork qq6 9 (fun h => qq20) fun h => qq21))) }
                                                                                                             have qq23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq22 0 qq14 21 rfl rfl)
                                                                                                             have qq24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq23)
                                                                                                             have qq27 := fun (qq25 : Tropic.Good qq6 false false qq2) => have qq26 := (@Iff.mpr _ (Tropic.Good qq6 true true qq2)
                                                                                                               (Tropic.Op.leSub qq6 y x) (Tropic.Step.of_zero qq6 qq2 true qq25) :); (Iff.mp (Tropic.Op.ltNot qq6 x y) j qq26 :)
                                                                                                             have qq28 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq6 qq22 2 qq2 21 rfl rfl) _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 1 qq3 21 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq3) qq27
                                                                                                             have qq29 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq28
                                                                                                             have qq31 := Tropic.Step.inv_good qq6 qq16 ((a s)⁻¹) rfl true true
                                                                                                             have qq32 := Tropic.Step.inv_good qq6 qq16 ((a s)⁻¹) rfl false false
                                                                                                             have qq35 := fun (qq30 : Tropic.Good qq6 false false qq16) => have qq33 := (Tropic.Step.of_zero qq6 ((a s)⁻¹) true
                                                                                                               (Iff.mpr qq32 qq30) :); (@Iff.mp (0 < qq16) (¬Tropic.Good qq6 true true qq16) (Tropic.Op.ltNot qq6 qq8 qq16) (HB.a_pos (I s))
                                                                                                                                          (Iff.mp qq31 qq33) :)
                                                                                                             have qq36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 3 qq16 21 rfl rfl) _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 0 qq14 21 rfl rfl) (@And.left _ _ hs) qq35 (Tropic.Mag.rootMark qq6 (Scale.v G))
                                                                                                             have qq38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 6 qq17 21 rfl rfl) _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 4 x 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 3 qq16 21 rfl rfl) (Tropic.Op.subRow qq6 qq16 x)
                                                                                                             have qq39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq2 _
                                                                                                               (Tropic.spot_intro qq6 qq22 2 qq2 21 rfl rfl) x _ (@Tropic.spot_intro qq6 qq22 4 x 21 rfl rfl) y _
                                                                                                               (@Tropic.spot_intro qq6 qq22 5 y 21 rfl rfl) (@Tropic.Op.subRow qq6 y x))) _ qq38
                                                                                                             have qq40 := Tropic.spot_intro qq6 qq22 8 (HB.b (I s)) 21 rfl rfl
                                                                                                             have qq41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 7 qq18 21 rfl rfl) _ _ qq40 _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 5 y 21 rfl rfl) (Tropic.Op.subRow qq6 y (HB.b (I s)))
                                                                                                             have qq42 := Tropic.Op.scaleMul qq6 2 qq16 qq20 1 2 rfl (Tropic.Op.castRow qq6 2)
                                                                                                             have qq43 := Tropic.Lin.rscale qq6 qq22 qq20 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro qq6 qq22 9 qq20 21 rfl rfl) qq16
                                                                                                               (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro qq6 qq22 3 qq16 21 rfl rfl) 1 2 qq42
                                                                                                             have qq44 := Tropic.Lin.rzNeg qq6 qq22 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 9)) 1) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 2))) qq43
                                                                                                             have qq45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 10 qq21 21 rfl rfl) _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 9 qq20 21 rfl rfl) _ _ qq40 (Tropic.Op.subRow qq6 (HB.b (I s)) qq20)
                                                                                                             have qq46 := Tropic.Lin.rzPlus _ _ _ qq41 _ (Tropic.Lin.rzPlus _ _ _ qq44 _ qq45)
                                                                                                             have qq47 := Tropic.Lin.ofZero _ _ true qq2 _ (Tropic.Lin.rzPlus _ _ _ qq39 _ qq46)
                                                                                                             have qq50 := @Iff.mp _ (Tropic.Good qq6 true true qq17) (Tropic.Op.leSub qq6 qq16 x) i
                                                                                                             have qq51 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq6 qq22 6 qq17 21 rfl rfl) qq50
                                                                                                             have qq52 := @Iff.mp _ (Tropic.Good qq6 true true qq18) (Tropic.Op.leSub qq6 y (HB.b (I s))) k
                                                                                                             have qq53 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq6 qq22 7 qq18 21 rfl rfl) qq52
                                                                                                             have qq54 := @Iff.mp _ (Tropic.Good qq6 true true qq21) (Tropic.Op.leSub qq6 (HB.b (I s)) qq20) (Params.b_le s)
                                                                                                             have qq55 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq6 qq22 10 qq21 21 rfl rfl) qq54
                                                                                                             have qq56 := Tropic.Lin.plus qq6 qq22 true qq2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) qq53 (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 21 10))) qq55
                                                                                                             have qq57 := Tropic.Lin.plus qq6 qq22 true qq2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) qq51 (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) qq56
                                                                                                             have qq60 := fun (qq58 : Tropic.Good qq6 true true qq2) => Iff.mp (Tropic.Op.ltNot qq6 x y) j (@Iff.mpr _ _
                                                                                                               (Tropic.Op.leSub qq6 y x) qq58)
                                                                                                             have qq62 := fun (qq37 : ¬Tropic.Cmp qq6 (Tropic.Step.two qq6) qq2 qq16) => have qq48 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 3 qq16 21 rfl rfl) qq37 :); have qq49 := (Tropic.Lin.plus qq6 qq22 true qq2 (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot
                                                                                                               (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                               (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                               (Nat.pow 21 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 2)))) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 21 8))))))) qq47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) qq48 :);
                                                                                                               (Tropic.Lin.finish qq6 qq22 true qq2 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro qq6 qq22 2 qq2 21 rfl rfl)
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                  (Tropic.Pack.spot (Nat.pow 21 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))
                                                                                                                  (Tropic.Lin.plus _ _ _ _ _ qq49 _ qq57) 0 (@Tropic.checked qq6 qq22 _ 21 rfl rfl) qq60 :)
                                                                                                             have qq63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 2 qq2 21 rfl rfl) _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 3 qq16 21 rfl rfl) (Classical.byContradiction qq62) qq27 (Tropic.Mag.twoMark qq6 (Scale.v G))
                                                                                                             have qq64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq36 2) _ (Tropic.Mag.times _ _ _ _ qq63 2)
                                                                                                             have qq65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq24 _ qq29) _ qq64
                                                                                                             have qq66 := Tropic.checked qq6 qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 21 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 21 2)))) 2)))) 21 rfl rfl
                                                                                                             have qq68 := fun (qq1 : ¬Scale.Mod G qq3) => have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                               (Tropic.spot_intro qq6 qq22 0 qq14 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq3 21 rfl rfl) qq1 qq15 _ qq65 qq66 :);
                                                                                                               (Tropic.Mag.finish _ _ qq67 :)
                                                                                                             exact Classical.byContradiction qq68)),
      Scale.res_le_iff (by (set_option backward.isDefEq.respectTransparency false in
                            let qq2 := trim s x y
                            let qq3 := mu qq2 / y
                            let qq4 := nu qq2 - qq3
                            have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                            let qq8 := I qq2
                            let qq9 := HB.a qq8
                            let qq10 := Tropic.Step.zero qq7
                            let qq11 := (a qq2)⁻¹
                            have qq12 := Tropic.Step.inv_good qq7 qq9 qq11 rfl false false
                            have qq16 := fun (qq5 : Tropic.Good qq7 false false qq9) => have qq13 := (Tropic.Step.of_zero qq7 qq11 true (Iff.mpr qq12 qq5) :); have qq14 := (Iff.mp (Tropic.Step.inv_good qq7 qq9 qq11 rfl true true) qq13 :);
                              (@Iff.mp (0 < qq9) (¬Tropic.Good qq7 true true qq9) (Tropic.Op.ltNot qq7 qq10 qq9) (HB.a_pos qq8) qq14 :)
                            let qq17 := Tropic.Step.one qq7
                            have qq18 := Tropic.Step.cmp_link qq7 (Scale.v G) qq9 qq17 (@And.left _ _ t) qq16
                            let qq19 := Slot.t qq2
                            let qq20 := HB.ell qq8
                            let qq21 := qq19 * ell qq2
                            let qq22 := mu qq2 / a qq2
                            let qq23 := a s ^ 3
                            let qq24 := Slot.t s / qq23
                            let qq25 := (y - x) ^ 2
                            let qq26 := qq24 * qq25
                            let qq27 := Tropic.Op.sub qq7 qq4 qq26
                            let qq28 := Tropic.Op.sub qq7 (nu qq2) qq22
                            have qq29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let qq30 := Tropic.Op.sub qq7 y x
                            let qq31 := HB.a (I s)
                            let qq32 := (a s)⁻¹
                            let qq33 := mu qq2 / b qq2
                            let qq34 : (Tropic.Basis qq7) := { base := 47, env := Tropic.fork qq7 17 (Tropic.fork qq7 8 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq17) fun h => qq4) (Tropic.fork qq7 2 (fun h =>
                                                                 Tropic.Step.cost qq7 (Scale.v G)) fun h => Scale.v G)) (Tropic.fork qq7 5 (Tropic.fork qq7 4 (fun h => qq19) fun h => qq20) (Tropic.fork qq7 6 (fun h => qq21)
                                                                 (Tropic.fork qq7 7 (fun h => qq11) fun h => qq22)))) (Tropic.fork qq7 12 (Tropic.fork qq7 10 (Tropic.fork qq7 9 (fun h => qq27) fun h => qq28) (Tropic.fork qq7 11 (fun h => 2)
                                                                 fun h => Tropic.Op.sub qq7 2 (Scale.v G))) (Tropic.fork qq7 14 (Tropic.fork qq7 13 (fun h => Tropic.Op.sub qq7 qq17 qq20) fun h => qq26) (Tropic.fork qq7 15 (fun h => qq30)
                                                                 (Tropic.fork qq7 16 (fun h => x) fun h => y))))) (Tropic.fork qq7 26 (Tropic.fork qq7 21 (Tropic.fork qq7 19 (Tropic.fork qq7 18 (fun h => Tropic.Op.sub qq7 qq9 x) fun h =>
                              qq9) (Tropic.fork qq7 20 (fun h => Tropic.Op.sub qq7 (HB.b qq8) y) fun h => HB.b qq8)) (Tropic.fork qq7 23 (Tropic.fork qq7 22 (fun h => 2 * a qq2) fun h => Tropic.Op.sub qq7 (HB.b qq8) (2 * a qq2))
                              (Tropic.fork qq7 24 (fun h => qq31) (Tropic.fork qq7 25 (fun h => qq32) fun h => Slot.t s)))) (Tropic.fork qq7 31 (Tropic.fork qq7 28 (Tropic.fork qq7 27 (fun h => qq23) fun h => Tropic.Op.inv qq7 qq23)
                              (Tropic.fork qq7 29 (fun h => qq24) (Tropic.fork qq7 30 (fun h => qq25) fun h => qq3))) (Tropic.fork qq7 33 (Tropic.fork qq7 32 (fun h => nu qq2) fun h => Tropic.Op.inv qq7 y) (Tropic.fork qq7 34 (fun h =>
                              Tropic.Op.sub qq7 qq31 x) (Tropic.fork qq7 35 (fun h => Tropic.Op.sub qq7 qq33 (nu qq2)) fun h => qq33))))) }
                            have qq35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl)
                            have qq36 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq35)
                            have qq37 := Tropic.spot_intro qq7 qq34 2 (Tropic.Step.cost qq7 (Scale.v G)) 47 rfl rfl
                            have qq38 := Tropic.Mag.marked _ _ _ _ _ qq37 (Tropic.Mag.rootMark qq7 (Scale.v G))
                            have qq39 := Tropic.spot_intro qq7 qq34 3 (Scale.v G) 47 rfl rfl
                            have qq41 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq34 11 2 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
                            have qq42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 13 _ 47 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq34 5 qq20 47 rfl rfl) qq17 _
                              (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) (@Tropic.Op.subRow qq7 qq17 qq20))) 2
                            have qq43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 12 _ 47 rfl rfl) _ _ qq39 _ _ (Tropic.spot_intro qq7 qq34 11 2 47 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _ qq42
                            have qq44 := Tropic.Lin.ofZero _ _ true qq20 _ (Tropic.Lin.rzPlus _ _ _ qq41 _ qq43)
                            have qq48 := fun (qq46 : ¬Tropic.Good qq7 true false (Tropic.Op.sub qq7 qq17 qq20)) => @Iff.mp (qq20 < 1) _ (Tropic.Op.ltNot qq7 qq20 qq17) (ell_lt qq2) (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq17 qq20)
                              (@Tropic.Step.sign_cover qq7 _ qq46))
                            have qq49 := Tropic.Lin.ofGood _ _ _ qq20 _ _ _ (@Tropic.spot_intro qq7 qq34 13 _ 47 rfl rfl) (Classical.byContradiction qq48)
                            have qq50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 13)) qq49 2
                            have qq51 := Tropic.spot_intro qq7 qq34 12 (Tropic.Op.sub qq7 2 (Scale.v G)) 47 rfl rfl
                            have qq52 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 2 (Scale.v G))) (Tropic.Op.leSub qq7 2 (Scale.v G)) (Scale.two_le G)
                            have qq53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Lin.ofGood _ _ _ qq20 _ _ _ qq51 qq52) _ qq50
                            have qq55 := fun (qq40 : ¬Tropic.Promo qq7 true qq20 (Scale.v G)) => have qq45 := (Tropic.Lin.plus _ _ _ _ _ qq44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))
                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq39 qq40) :); (Tropic.Lin.finish qq7 qq34 true qq20 true (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.spot_intro qq7 qq34 5 qq20 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                   (Nat.pow 47 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.spot (Nat.pow 47 3)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 47 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 13)) 2)))
                                                                                   (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq53) 1 (@Tropic.checked qq7 qq34 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq7 qq10 qq20) (@HB.ell_pos qq8)) :)
                            have qq56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq55)
                            have qq59 := fun (qq57 : Tropic.Good qq7 false false qq20) => @Iff.mp (0 < qq20) (¬Tropic.Good qq7 true true qq20) (Tropic.Op.ltNot qq7 qq10 qq20) (HB.ell_pos qq8) (Tropic.Step.of_zero qq7 qq20 true qq57)
                            let qq60 := Tropic.Step.two qq7
                            have qq61 := Tropic.Mag.weak _ _ _ qq60 _ _ qq39 _ _ qq37 (Tropic.Step.cost_lb qq7 (Scale.v G)) (Tropic.Step.cmp_link _ qq60 _ _ qq56 qq59) (Tropic.Mag.twoMark qq7 (Scale.v G))
                            have qq64 := fun (qq62 : Tropic.Good qq7 false false qq19) => @Iff.mp (0 < qq19) (¬Tropic.Good qq7 true true qq19) (Tropic.Op.ltNot qq7 qq10 qq19) (t_pos qq2) (Tropic.Step.of_zero qq7 qq19 true qq62)
                            have qq65 := Tropic.Step.prod_nz qq7 qq19 qq20 qq21 rfl qq64 qq59
                            have qq66 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq34 4 qq19 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 5 qq20 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 6 qq21 47 rfl rfl) rfl qq65
                            have qq69 := fun (qq67 : Tropic.Good qq7 false false qq11) => @Iff.mp (0 < qq9) (¬Tropic.Good qq7 true true qq9) (Tropic.Op.ltNot qq7 qq10 qq9) (HB.a_pos qq8) (@Iff.mp _ _
                              (Tropic.Step.inv_good qq7 qq9 qq11 rfl true true) (@Tropic.Step.of_zero qq7 qq11 _ qq67))
                            have qq70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 7 qq11 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) (And.left (@And.right _ _ t)) qq69 (Tropic.Mag.rootMark qq7 (Scale.v G))
                            have qq71 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq66
                            have qq72 := Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq71 _ qq70)
                            have qq73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq36 _ qq38) _ qq72
                            have qq74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 4 qq19 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) (And.right (@And.right _ _ t)) qq64 (Tropic.Mag.rootMark qq7 (Scale.v G))
                            have qq75 := Tropic.Step.prod_nz qq7 qq21 qq11 qq22 (Tropic.Op.divRow qq7 qq21 qq9) qq65 qq69
                            have qq76 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq34 6 qq21 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 7 qq11 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 8 qq22 47 rfl rfl)
                              (Tropic.Op.divRow qq7 qq21 qq9) qq75
                            have qq78 := Tropic.Lin.ofZero _ _ false qq4 _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 qq27 _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) qq26 _
                              (@Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) (@Tropic.Op.subRow qq7 qq4 qq26)))
                            have qq81 := Tropic.Step.inv_good qq7 qq31 qq32 rfl false false
                            have qq85 := fun (qq80 : Tropic.Good qq7 false false qq31) => have qq82 := (Tropic.Step.of_zero qq7 qq32 true (Iff.mpr qq81 qq80) :); have qq83 := (Iff.mp
                              (Tropic.Step.inv_good qq7 qq31 qq32 rfl true true) qq82 :); (@Iff.mp (0 < qq31) (¬Tropic.Good qq7 true true qq31) (Tropic.Op.ltNot qq7 qq10 qq31) (HB.a_pos (I s)) qq83 :)
                            have qq86 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq34 24 qq31 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 25 qq32 47 rfl rfl) rfl qq85
                            have qq87 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq86) 3
                            have qq90 := fun (qq88 : Tropic.Good qq7 false false qq32) => @Iff.mp (0 < qq31) (¬Tropic.Good qq7 true true qq31) (Tropic.Op.ltNot qq7 qq10 qq31) (HB.a_pos (I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good qq7 qq31 qq32 rfl true true) (@Tropic.Step.of_zero qq7 qq32 _ qq88))
                            have qq91 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 25 qq32 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) (And.left (@And.right _ _ hs)) qq90 (Tropic.Mag.rootMark qq7
                              (Scale.v G))
                            have qq92 := Tropic.Mag.plus _ _ _ _ qq87 _ (Tropic.Mag.times _ _ _ _ qq91 3)
                            have qq93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq36 5) _ qq92
                            have qq94 := Tropic.spot_intro qq7 qq34 26 (Slot.t s) 47 rfl rfl
                            have qq97 := fun (qq95 : Tropic.Good qq7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq7 true true (Slot.t s)) (Tropic.Op.ltNot qq7 qq10 (Slot.t s)) (t_pos s) (Tropic.Step.of_zero qq7
                              (Slot.t s) true qq95)
                            have qq98 := Tropic.Mag.weak _ _ _ _ _ _ qq94 _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) (And.right (@And.right _ _ hs)) qq97 (Tropic.Mag.rootMark qq7 (Scale.v G))
                            have qq99 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit qq7 qq34 _ (@Tropic.Mag.ofPow qq7 qq34 qq31 _ (Tropic.spot_intro qq7 qq34 24 qq31 47 rfl rfl) qq23 _
                              (@Tropic.spot_intro qq7 qq34 27 qq23 47 rfl rfl) 3 rfl qq85))
                            have qq100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq7 qq34 _ _ (@Tropic.Mag.weak qq7 qq34 _ _ qq9 _ (@Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) qq17 _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl)
                              (@And.left _ _ t) qq16 (Tropic.Mag.rootMark qq7 (Scale.v G))) 2) _ qq99
                            have qq101 := Tropic.Mag.plus _ _ _ _ qq93 _ (Tropic.Mag.plus _ _ _ _ qq98 _ qq100)
                            have qq106 := fun (qq102 : Tropic.Good qq7 false false qq23) => have qq103 := (Tropic.Step.of_zero qq7 qq32 true (@Iff.mpr _ _ qq81 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq7 qq31 qq23 2 rfl) qq102)) :);
                              have qq104 := (Iff.mp (Tropic.Step.inv_good qq7 qq31 qq32 rfl true true) qq103 :); (@Iff.mp (0 < qq31) (¬Tropic.Good qq7 true true qq31) (Tropic.Op.ltNot qq7 qq10 qq31) (HB.a_pos (I s)) qq104 :)
                            have qq107 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq34 27 qq23 47 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq34 28 _ 47 rfl rfl) rfl qq106
                            have qq108 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq107)
                            have qq113 := fun (qq109 : Tropic.Good qq7 false false (Tropic.Op.inv qq7 qq23)) => have qq110 := (Iff.mpr qq81 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq7 qq31 qq23 2 rfl) (@Iff.mp _ _
                              (@Tropic.Step.inv_good qq7 qq23 _ rfl _ _) qq109)) :); have qq111 := (Iff.mp (Tropic.Step.inv_good qq7 qq31 qq32 rfl true true) (Tropic.Step.of_zero qq7 qq32 true qq110) :);
                              (@Iff.mp (0 < qq31) (¬Tropic.Good qq7 true true qq31) (Tropic.Op.ltNot qq7 qq10 qq31) (HB.a_pos (I s)) qq111 :)
                            have qq114 := Tropic.Step.prod_nz qq7 (Slot.t s) (Tropic.Op.inv qq7 qq23) qq24 (Tropic.Op.divRow qq7 (Slot.t s) qq23) qq97 qq113
                            have qq115 := Tropic.Mag.ofMul _ _ _ _ qq94 _ _ (@Tropic.spot_intro qq7 qq34 28 _ 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 29 qq24 47 rfl rfl) (Tropic.Op.divRow qq7 (Slot.t s) qq23) qq114
                            have qq118 := fun (qq116 : Tropic.Good qq7 false false qq30) => have qq117 := (@Iff.mpr _ (Tropic.Good qq7 true true qq30) (Tropic.Op.leSub qq7 y x) (Tropic.Step.of_zero _ _ true qq116) :);
                              (Iff.mp (Tropic.Op.ltNot qq7 x y) j qq117 :)
                            have qq119 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 30 qq25 47 rfl rfl) _ rfl qq118
                            have qq120 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq115
                            have qq121 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq119
                            have qq122 := Tropic.Mag.plus _ _ _ _ qq108 _ (Tropic.Mag.plus _ _ _ _ qq120 _ qq121)
                            have qq126 := fun (qq123 : Tropic.Good qq7 false false qq25) => have qq124 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq7 qq30 qq25 1 rfl) qq123) :); have qq125 := (@Iff.mpr _
                              (Tropic.Good qq7 true true qq30) (Tropic.Op.leSub qq7 y x) qq124 :); (Iff.mp (Tropic.Op.ltNot qq7 x y) j qq125 :)
                            have qq127 := Tropic.Step.prod_nz qq7 qq24 qq25 qq26 rfl qq114 qq126
                            have qq128 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq34 29 qq24 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 30 qq25 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) rfl qq127
                            have qq131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 qq30 _ (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) x _ (@Tropic.spot_intro qq7 qq34 16 x 47 rfl rfl) y _
                              (@Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) (@Tropic.Op.subRow qq7 y x))) _ (@Tropic.Lin.radd qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 18 _ 47 rfl rfl) x _ (@Tropic.spot_intro qq7 qq34 16 x 47 rfl rfl) qq9 _
                              (Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) (@Tropic.Op.subRow qq7 qq9 x))
                            have qq132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.rscale qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 22 _ 47 rfl rfl) qq9 _ (Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) 1 2
                              (@Tropic.Op.scaleMul qq7 _ qq9 _ 1 2 rfl (Tropic.Op.castRow qq7 2)))) _ (@Tropic.Lin.radd qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 23 _ 47 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq34 22 _ 47 rfl rfl) _ _
                              (@Tropic.spot_intro qq7 qq34 21 _ 47 rfl rfl) (@Tropic.Op.subRow qq7 _ _))
                            have qq133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 20 _ 47 rfl rfl) y _ (@Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) _ _
                              (@Tropic.spot_intro qq7 qq34 21 _ 47 rfl rfl) (@Tropic.Op.subRow qq7 _ y))) _ qq132
                            have qq134 := Tropic.Lin.ofZero _ _ true qq30 _ (Tropic.Lin.rzPlus _ _ _ qq131 _ qq133)
                            have qq137 := Tropic.spot_intro qq7 qq34 18 (Tropic.Op.sub qq7 qq9 x) 47 rfl rfl
                            have qq138 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 qq9 x) l)
                            have qq139 := Tropic.spot_intro qq7 qq34 20 (Tropic.Op.sub qq7 (HB.b qq8) y) 47 rfl rfl
                            have qq140 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ y) r)
                            have qq141 := Tropic.spot_intro qq7 qq34 23 (Tropic.Op.sub qq7 (HB.b qq8) (2 * a qq2)) 47 rfl rfl
                            have qq142 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (HB.b qq8) (2 * a qq2))) (Tropic.Op.leSub qq7 (HB.b qq8) (2 * a qq2)) (Params.b_le qq2)
                            have qq143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq139 qq140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 23)))
                              (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq141 qq142)
                            have qq144 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq137 qq138) _ qq143
                            have qq147 := fun (qq145 : Tropic.Good qq7 true true qq30) => Iff.mp (Tropic.Op.ltNot qq7 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub qq7 y x) qq145)
                            have qq149 := fun (qq130 : ¬Tropic.Cmp qq7 qq60 qq30 qq9) => have qq135 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) qq130 :);
                              have qq136 := (Tropic.Lin.plus _ _ _ _ _ qq134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) qq135 :);
                              (Tropic.Lin.finish qq7 qq34 true qq30 true (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))))) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23))
                                 (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 47 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 23)))))) (Tropic.Lin.plus _ _ _ _ _ qq136 _ qq144) 0
                                 (@Tropic.checked qq7 qq34 _ 47 rfl rfl) qq147 :)
                            have qq150 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) (Classical.byContradiction qq149) qq118 (Tropic.Mag.twoMark qq7
                              (Scale.v G))
                            have qq152 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq128
                            have qq162 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq76
                            have qq165 := Tropic.spot_intro qq7 qq34 32 (nu qq2) 47 rfl rfl
                            have qq166 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 31 qq3 47 rfl rfl) _ _ qq165 (Tropic.Op.subRow qq7 (nu qq2) qq3)
                            have qq167 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl)
                              (Tropic.Op.subRow qq7 qq4 qq26)
                            have qq168 := Tropic.Lin.rzPlus _ _ _ qq167 _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 qq28 _ (Tropic.spot_intro qq7 qq34 10 qq28 47 rfl rfl) qq22 _
                              (Tropic.spot_intro qq7 qq34 8 qq22 47 rfl rfl) _ _ qq165 (@Tropic.Op.subRow qq7 _ qq22)))
                            have qq169 := Tropic.Lin.ofZero _ _ true qq27 _ (Tropic.Lin.rzPlus _ _ _ qq166 _ qq168)
                            have qq171 := Tropic.spot_intro qq7 qq34 33 (Tropic.Op.inv qq7 y) 47 rfl rfl
                            have qq173 := Tropic.spot_intro qq7 qq34 34 (Tropic.Op.sub qq7 qq31 x) 47 rfl rfl
                            have qq174 := Tropic.Lin.radd _ _ _ _ qq173 _ _ (Tropic.spot_intro qq7 qq34 16 x 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 24 qq31 47 rfl rfl) (Tropic.Op.subRow qq7 qq31 x)
                            have qq175 := Tropic.Lin.rzPlus _ _ _ qq174 _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 qq30 _ (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) x _ (Tropic.spot_intro qq7 qq34 16 x 47 rfl rfl) y _
                              (Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) (@Tropic.Op.subRow qq7 y x)))
                            have qq178 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq31 x)) (Tropic.Op.leSub qq7 qq31 x) i
                            have qq181 := fun (qq179 : ¬Tropic.Good qq7 true false qq30) => Iff.mp (Tropic.Op.ltNot qq7 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub qq7 y x) (@Tropic.Step.sign_cover qq7 qq30 qq179))
                            have qq182 := Tropic.Lin.ofGood _ _ _ qq31 _ _ _ (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) (Classical.byContradiction qq181)
                            have qq183 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34))) (Tropic.Lin.ofGood _ _ _ qq31 _ _ _ qq173 qq178) (Tropic.Pack.spot (Nat.pow 47 15)) qq182
                            have qq185 := fun (qq172 : ¬Tropic.Cmp qq7 qq60 qq31 y) => have qq176 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) qq172 :); have qq177 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true qq31 _ qq175) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))) qq176 :);
                              (Tropic.Lin.finish qq7 qq34 true qq31 true (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.spot_intro qq7 qq34 24 qq31 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17)))) (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34))) (Tropic.Pack.spot (Nat.pow 47 15)))) (Tropic.Lin.plus _ _ _ _ _ qq177 _ qq183) 0 (@Tropic.checked qq7 qq34 _ 47 rfl rfl) (@Iff.mp _ _
                              (Tropic.Op.ltNot qq7 qq10 qq31) (HB.a_pos (I s))) :)
                            have qq186 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq185) qq85
                            have qq187 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) _ _ qq171 rfl qq186
                            have qq188 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq187)
                            have qq191 := fun (qq189 : Tropic.Good qq7 false false (Tropic.Op.inv qq7 y)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq185) qq85 (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 y _ rfl _ _) qq189)
                            have qq192 := Tropic.Step.prod_nz _ qq21 _ qq3 (Tropic.Op.divRow qq7 qq21 y) qq65 qq191
                            have qq193 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq34 6 qq21 47 rfl rfl) _ _ qq171 _ _ (Tropic.spot_intro qq7 qq34 31 qq3 47 rfl rfl) (Tropic.Op.divRow qq7 qq21 y) qq192
                            have qq194 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq193
                            have qq195 := Tropic.Mag.plus _ _ _ _ qq71 _ (Tropic.Mag.plus _ _ _ _ qq188 _ qq194)
                            have qq196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq34 _ _ qq36 _ (@Tropic.Mag.plus qq7 qq34 _ _ qq38 _ qq61)) _ qq195
                            have qq198 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq86
                            have qq199 := Tropic.Mag.plus _ _ _ _ qq91 _ qq74
                            have qq211 := fun (qq209 : ¬Tropic.Good qq7 true false qq19) => @Iff.mp (0 < qq19) (¬Tropic.Good qq7 true true qq19) (Tropic.Op.ltNot qq7 qq10 qq19) (t_pos qq2) (Tropic.Step.sign_cover _ _ qq209)
                            have qq214 := fun (qq212 : ¬Tropic.Good qq7 true false qq20) => @Iff.mp (0 < qq20) (¬Tropic.Good qq7 true true qq20) (Tropic.Op.ltNot qq7 qq10 qq20) (HB.ell_pos qq8) (Tropic.Step.sign_cover _ _ qq212)
                            have qq215 := Tropic.Step.prod_sign qq7 qq19 qq20 qq21 rfl false false (Classical.byContradiction qq211) (Classical.byContradiction qq214)
                            have qq218 := fun (qq216 : ¬Tropic.Good qq7 true false qq11) => @Iff.mp (0 < qq9) (¬Tropic.Good qq7 true true qq9) (Tropic.Op.ltNot qq7 qq10 qq9) (HB.a_pos qq8) (@Iff.mp _ _
                              (Tropic.Step.inv_good qq7 qq9 qq11 rfl true true) (@Tropic.Step.sign_cover qq7 qq11 qq216))
                            have qq219 := Tropic.Step.prod_sign qq7 qq21 qq11 qq22 (Tropic.Op.divRow qq7 qq21 qq9) false false qq215 (Classical.byContradiction qq218)
                            have qq220 := Tropic.Lin.ofGood _ _ _ qq27 false _ _ (Tropic.spot_intro qq7 qq34 8 qq22 47 rfl rfl) qq219
                            have qq232 := Tropic.Mag.weak _ _ _ qq60 _ _ (Tropic.spot_intro qq7 qq34 5 qq20 47 rfl rfl) _ _ qq39 qq56 qq59 (Tropic.Mag.twoMark qq7 (Scale.v G))
                            have qq234 := Tropic.Lin.ofZero _ _ true qq28 _ (@Tropic.Lin.rzPlus qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 _ _ (@Tropic.spot_intro qq7 qq34 35 _ 47 rfl rfl) _ _ qq165 qq33 _
                              (@Tropic.spot_intro qq7 qq34 36 qq33 47 rfl rfl) (@Tropic.Op.subRow qq7 qq33 _)) _ (@Tropic.Lin.radd qq7 qq34 qq28 _ (Tropic.spot_intro qq7 qq34 10 qq28 47 rfl rfl) qq22 _
                              (Tropic.spot_intro qq7 qq34 8 qq22 47 rfl rfl) _ _ qq165 (@Tropic.Op.subRow qq7 _ qq22)))
                            let qq237 := Tropic.Op.inv qq7 (HB.b qq8)
                            have qq238 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq34 _ _ qq137 x _ (Tropic.spot_intro qq7 qq34 16 x 47 rfl rfl) qq9 _ (Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) (@Tropic.Op.subRow qq7 qq9 x)) _
                              (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 _ _ qq139 y _ (Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq34 21 _ 47 rfl rfl) (@Tropic.Op.subRow qq7 _ y)))
                            have qq239 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq34 _ (@Tropic.Lin.radd qq7 qq34 qq30 _ (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) x _ (Tropic.spot_intro qq7 qq34 16 x 47 rfl rfl) y _
                              (Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) (@Tropic.Op.subRow qq7 y x))) _ qq238
                            have qq240 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (Tropic.spot_intro qq7 qq34 19 qq9 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq9 qq11 rfl _ _) (Classical.byContradiction qq218))
                            have qq241 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq30 _ qq239) (Tropic.Pack.spot (Nat.pow 47 19)) qq240
                            have qq242 := Tropic.spot_intro qq7 qq34 21 (HB.b qq8) 47 rfl rfl
                            have qq243 := Tropic.Step.inv_good qq7 (HB.b qq8) qq237 rfl true true
                            have qq245 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq137 qq138) (Tropic.Pack.spot (Nat.pow 47 20))
                              (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq139 qq140)
                            have qq248 := fun (qq236 : ¬Tropic.Good qq7 true false qq237) => have qq244 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq242 (Iff.mp qq243 (Tropic.Step.sign_cover _ _ qq236)) :);
                              have qq246 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))) qq244 _ qq245 :);
                              (Tropic.Lin.finish qq7 qq34 true qq30 true (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.spot_intro qq7 qq34 15 qq30 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))))))) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 47 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Lin.plus _ _ _ _ _ qq241 _ qq246) 0
                                 (@Tropic.checked qq7 qq34 _ 47 rfl rfl) qq147 :)
                            have qq249 := Tropic.Step.prod_sign qq7 qq21 qq237 qq33 (Tropic.Op.divRow qq7 qq21 (HB.b qq8)) false false qq215 (Classical.byContradiction qq248)
                            have qq250 := fun (qq235 : Tropic.Promo qq7 false qq28 qq33) => Tropic.Step.promo_sign _ _ _ _ qq235 qq249
                            have qq251 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 36 qq33 47 rfl rfl) qq250
                            have qq252 := Tropic.Lin.plus _ _ _ _ _ qq234 (Tropic.Pack.spot (Nat.pow 47 36)) qq251
                            have qq253 := Tropic.spot_intro qq7 qq34 35 (Tropic.Op.sub qq7 qq33 (nu qq2)) 47 rfl rfl
                            have qq254 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq33 (nu qq2))) (Tropic.Op.leSub qq7 qq33 (nu qq2)) (@And.left _ _ (@nu_bounds qq2))
                            have qq267 := Tropic.checked qq7 qq34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 7)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 47 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))))))))) 47 rfl rfl
                            have qq269 := fun (qq1 : ¬Scale.Mod G qq4) => have qq155 := (fun (qq79 : Tropic.Cmp qq7 qq60 qq4 qq26) => have qq129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) _ _
                              (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) qq79 (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1) (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq151 := (Tropic.Mag.plus _ _ _ _ qq129 _
                              (Tropic.Mag.times _ _ _ _ qq150 2) :); have qq153 := (Tropic.Mag.plus _ _ _ _ qq122 _ (Tropic.Mag.plus _ _ _ _ qq152 _ qq151) :); have qq154 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) qq1 qq18 _ (Tropic.Mag.plus _ _ _ _ qq101 _ qq153) (@Tropic.checked qq7 qq34 _ 47 rfl rfl) :);
                              (Tropic.Mag.finish _ _ qq154 :) :); have qq156 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) qq155 :); have qq160 := (fun (qq77 : ¬Tropic.Cmp qq7 qq60 qq4 qq27) =>
                              have qq157 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) qq77 :); have qq158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 14)) qq156 (Tropic.Pack.spot
                              (Nat.pow 47 9)) qq157 :); (Tropic.Lin.finish qq7 qq34 false qq4 false (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14))
                              (Tropic.Pack.spot (Nat.pow 47 9)))) (Tropic.Lin.plus _ _ _ _ _ qq78 _ qq158) 0 (@Tropic.checked qq7 qq34 _ 47 rfl rfl) (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1) :) :);
                              have qq161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) (Classical.byContradiction qq160) (Tropic.Step.cmp_z qq7
                              (Scale.v G) qq4 qq17 qq1) (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq163 := (Tropic.Mag.plus _ _ _ _ qq74 _ (Tropic.Mag.plus _ _ _ _ qq162 _ qq161) :); have qq202 := (fun
                              (qq170 : Tropic.Promo qq7 true qq27 qq3) => have qq197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq34 _ _ qq161 _ (@Tropic.Mag.weak qq7 qq34 _ qq60 qq27 _
                              (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) qq3 _ (Tropic.spot_intro qq7 qq34 31 qq3 47 rfl rfl) (@Tropic.Step.promo_cmp qq7 qq27 qq3 _ qq170) (@Tropic.Step.cmp_link qq7 qq60 qq4 qq27
                              (Classical.byContradiction qq160) (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1)) (Tropic.Mag.twoMark qq7 (Scale.v G)))) _ (@Tropic.Mag.plus qq7 qq34 _ _ (@Tropic.Mag.weak qq7 qq34 _ qq60 qq20 _
                              (Tropic.spot_intro qq7 qq34 5 qq20 47 rfl rfl) _ _ qq39 qq56 qq59 (Tropic.Mag.twoMark qq7 (Scale.v G))) _ (@Tropic.Mag.weak qq7 qq34 _ qq60 qq31 _ (Tropic.spot_intro qq7 qq34 24 qq31 47 rfl rfl) y _
                              (Tropic.spot_intro qq7 qq34 17 y 47 rfl rfl) (Classical.byContradiction qq185) qq85 (Tropic.Mag.twoMark qq7 (Scale.v G)))) :); have qq200 := (Tropic.Mag.plus _ _ _ _
                              (Tropic.Mag.plus _ _ _ _ qq198 _ qq199) _ qq197 :); have qq201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) qq1 qq18 _
                              (Tropic.Mag.plus _ _ _ _ qq196 _ qq200) (@Tropic.checked qq7 qq34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq201 :) :); have qq203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                              (Tropic.spot_intro qq7 qq34 31 qq3 47 rfl rfl) qq202 :); have qq204 := (Tropic.Lin.plus _ _ _ _ _ qq169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31))) qq203 :); have qq207 := (fun
                              (qq205 : Tropic.Cmp qq7 qq60 qq27 qq26) => have qq206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) qq155 qq127 _
                              (@Tropic.Mag.plus qq7 qq34 qq60 _ (@Tropic.Mag.weak qq7 qq34 qq60 qq60 qq4 _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) qq27 _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) (Classical.byContradiction qq160)
                              (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1) (@Tropic.Mag.rootMark qq7 qq60)) _ (@Tropic.Mag.weak qq7 qq34 qq60 qq60 qq27 _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) qq26 _
                              (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) qq205 (@Tropic.Step.cmp_link qq7 qq60 qq4 qq27 (Classical.byContradiction qq160) (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1))
                              (@Tropic.Mag.rootMark qq7 qq60))) (@Tropic.checked qq7 qq34 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq206 :) :); have qq208 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro qq7 qq34 14 qq26 47 rfl rfl) qq207 :); have qq227 := (fun (qq224 : Tropic.Good qq7 true false qq27) => have qq225 := (Tropic.Step.sign_zero _ _ qq224 (@Iff.mp _ _
                              (@Tropic.Op.leSub qq7 qq4 qq26) q) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq160) (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1) qq225 :) :); have qq229 := (fun
                              (qq164 : ¬Tropic.Cmp qq7 qq60 qq27 qq28) => have qq221 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq7 qq34 10 qq28 47 rfl rfl) qq164 :); have qq222 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.spot (Nat.pow 47 8)) qq220 (Tropic.Pack.spot (Nat.pow 47 10)) qq221 :); have qq223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))) qq208 _ qq222 :);
                              (Tropic.Lin.finish qq7 qq34 true qq27 false (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.spot (Nat.pow 47 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 10))))) (Tropic.Lin.plus _ _ _ _ _ qq204 _ qq223) 0
                              (@Tropic.checked qq7 qq34 _ 47 rfl rfl) qq227 :) :); have qq230 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq160) (Tropic.Step.cmp_z qq7 (Scale.v G) qq4 qq17 qq1) :);
                              have qq231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 9 qq27 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 10 qq28 47 rfl rfl) (Classical.byContradiction qq229) qq230 (Tropic.Mag.twoMark qq7
                              (Scale.v G)) :); have qq260 := (fun (qq257 : Tropic.Good qq7 true false qq28) => have qq258 := (Tropic.Step.sign_zero _ _ qq257 (@Iff.mp _ _ (@Tropic.Op.leSub qq7 _ qq22) (@And.right _ _ (@nu_bounds qq2))) :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq229) qq230 qq258 :) :); have qq262 := (fun (qq233 : ¬Tropic.Cmp qq7 qq60 qq28 qq22) => have qq255 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro qq7 qq34 8 qq22 47 rfl rfl) qq233 :); have qq256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq253 qq254)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))) qq255 :); (Tropic.Lin.finish qq7 qq34 true qq28 false (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.spot_intro qq7 qq34 10 qq28 47 rfl rfl) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 35)) (Tropic.Pack.spot (Nat.pow 47 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32))))) (Tropic.Pack.spot (Nat.pow 47 36)))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Lin.plus _ _ _ _ _ qq252 _ qq256) 0
                              (@Tropic.checked qq7 qq34 _ 47 rfl rfl) qq260 :) :); have qq263 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq229) qq230 :); have qq264 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro qq7 qq34 10 qq28 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 8 qq22 47 rfl rfl) (Classical.byContradiction qq262) qq263 (Tropic.Mag.twoMark qq7 (Scale.v G)) :);
                              have qq265 := (Tropic.Mag.plus _ _ _ _ qq231 _ (Tropic.Mag.plus _ _ _ _ qq232 _ qq264) :); have qq266 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq163 _ qq265) :);
                              have qq268 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq34 0 qq17 47 rfl rfl) _ _ (Tropic.spot_intro qq7 qq34 1 qq4 47 rfl rfl) qq1 qq18 _ qq266 qq267 :); (Tropic.Mag.finish _ _ qq268 :)
                            exact Classical.byContradiction qq269)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let qq2 := a s ^ 3
                                                                         let qq3 := Slot.t s / qq2
                                                                         let qq4 := y - x
                                                                         let qq5 := qq4 ^ 2
                                                                         let qq6 := qq3 * qq5
                                                                         have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let qq9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq8 }
                                                                         let qq10 := HB.a (I (trim s x y))
                                                                         let qq11 := Tropic.Step.zero qq9
                                                                         let qq12 := (a (trim s x y))⁻¹
                                                                         have qq13 := Tropic.Step.inv_good qq9 qq10 qq12 rfl false false
                                                                         have qq17 := fun (qq7 : Tropic.Good qq9 false false qq10) => have qq14 := (Tropic.Step.of_zero qq9 qq12 true (Iff.mpr qq13 qq7) :); have qq15 := (Iff.mp
                                                                           (Tropic.Step.inv_good qq9 qq10 qq12 rfl true true) qq14 :); (@Iff.mp (0 < qq10) (¬Tropic.Good qq9 true true qq10) (Tropic.Op.ltNot qq9 qq11 qq10) (HB.a_pos (I
                                                                                                                                          (trim s x y))) qq15 :)
                                                                         let qq18 := Tropic.Step.one qq9
                                                                         have qq19 := Tropic.Step.cmp_link qq9 (Scale.v G) qq10 qq18 (@And.left _ _ t) qq17
                                                                         let qq20 := HB.a (I s)
                                                                         let qq21 := Tropic.Op.inv qq9 qq2
                                                                         let qq22 := Tropic.Op.sub qq9 qq20 x
                                                                         let qq23 := Tropic.Op.sub qq9 y (HB.b (I s))
                                                                         have qq24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let qq25 := Tropic.Op.sub qq9 (HB.b (I s)) (2 * a s)
                                                                         let qq26 : (Tropic.Basis qq9) := { base := 29, env := Tropic.fork qq9 7 (Tropic.fork qq9 3 (Tropic.fork qq9 1 (Tropic.fork qq9 0 (fun h => qq18) fun h => qq6)
                                                                                                              (Tropic.fork qq9 2 (fun h => qq20) fun h => qq2)) (Tropic.fork qq9 5 (Tropic.fork qq9 4 (fun h => qq21) fun h => Slot.t s)
                                                                                                              (Tropic.fork qq9 6 (fun h => qq3) fun h => qq4))) (Tropic.fork qq9 11 (Tropic.fork qq9 9 (Tropic.fork qq9 8 (fun h => qq5)
                                                                           fun h => (a s)⁻¹) (Tropic.fork qq9 10 (fun h => x) fun h => y)) (Tropic.fork qq9 13 (Tropic.fork qq9 12 (fun h => qq22) fun h => qq23) (Tropic.fork qq9 14 (fun h =>
                                                                           HB.b (I s)) (Tropic.fork qq9 15 (fun h => 2 * a s) fun h => qq25)))) }
                                                                         have qq27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq9 qq26 0 qq18 29 rfl rfl)
                                                                         have qq28 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq27)
                                                                         have qq30 := Tropic.Step.inv_good qq9 qq2 qq21 rfl false false
                                                                         have qq35 := fun (qq29 : Tropic.Good qq9 false false qq20) => have qq31 := (@Iff.mpr (Tropic.Good qq9 false false qq2) (Tropic.Good qq9 false false qq20)
                                                                           (Tropic.Step.pow_zero_link qq9 qq20 qq2 2 rfl) qq29 :); have qq32 := (Iff.mp (Tropic.Step.inv_good qq9 qq2 qq21 rfl true true) (Tropic.Step.of_zero _ _ true
                                                                           (Iff.mpr qq30 qq31)) :); have qq33 := (Iff.mp (Tropic.Step.pow_odd qq9 qq20 qq2 1 rfl true) qq32 :);
                                                                           (@Iff.mp (0 < qq20) (¬Tropic.Good qq9 true true qq20) (Tropic.Op.ltNot qq9 qq11 qq20) (HB.a_pos (I s)) qq33 :)
                                                                         have qq36 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq9 qq26 2 qq20 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq26 3 qq2 29 rfl rfl) _ (@Eq.refl (NSA.Obj.El
                                                                           (fixed ℝ)) qq2) qq35
                                                                         have qq37 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq36)
                                                                         have qq41 := fun (qq38 : Tropic.Good qq9 false false qq2) => have qq39 := (Iff.mp (Tropic.Step.pow_odd qq9 qq20 qq2 1 rfl true) (@Iff.mp _ _
                                                                           (Tropic.Step.inv_good qq9 qq2 qq21 rfl true true) (@Tropic.Step.of_zero qq9 qq21 _ (@Iff.mpr _ _ qq30 qq38))) :);
                                                                           (@Iff.mp (0 < qq20) (¬Tropic.Good qq9 true true qq20) (Tropic.Op.ltNot qq9 qq11 qq20) (HB.a_pos (I s)) qq39 :)
                                                                         have qq42 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq9 qq26 3 qq2 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq26 4 qq21 29 rfl rfl) rfl qq41
                                                                         have qq43 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq42)
                                                                         have qq44 := Tropic.spot_intro qq9 qq26 5 (Slot.t s) 29 rfl rfl
                                                                         have qq47 := fun (qq45 : Tropic.Good qq9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq9 true true (Slot.t s)) (Tropic.Op.ltNot qq9 qq11
                                                                           (Slot.t s)) (t_pos s) (Tropic.Step.of_zero qq9 (Slot.t s) true qq45)
                                                                         have qq50 := fun (qq48 : Tropic.Good qq9 false false qq21) => @Iff.mp (0 < qq20) (¬Tropic.Good qq9 true true qq20) (Tropic.Op.ltNot qq9 qq11 qq20) (HB.a_pos (I s))
                                                                           (@Iff.mp _ _ (Tropic.Step.pow_odd qq9 qq20 qq2 1 rfl true) (@Iff.mp _ _ (Tropic.Step.inv_good qq9 qq2 qq21 rfl true true) (@Tropic.Step.of_zero qq9 qq21 _ qq48)))
                                                                         have qq51 := Tropic.Step.prod_nz qq9 (Slot.t s) qq21 qq3 (Tropic.Op.divRow qq9 (Slot.t s) qq2) qq47 qq50
                                                                         have qq52 := Tropic.Mag.ofMul qq9 qq26 (Slot.t s) (Tropic.Pack.spot (Nat.pow 29 5)) qq44 qq21 (Tropic.Pack.spot (Nat.pow 29 4))
                                                                           (Tropic.spot_intro qq9 qq26 4 qq21 29 rfl rfl) qq3 (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro qq9 qq26 6 qq3 29 rfl rfl) (Tropic.Op.divRow qq9
                                                                           (Slot.t s) qq2) qq51
                                                                         have qq55 := fun (qq53 : Tropic.Good qq9 false false qq4) => have qq54 := (@Iff.mpr _ (Tropic.Good qq9 true true qq4) (Tropic.Op.leSub qq9 y x)
                                                                           (Tropic.Step.of_zero qq9 qq4 true qq53) :); (Iff.mp (Tropic.Op.ltNot qq9 x y) j qq54 :)
                                                                         have qq56 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq9 qq26 7 qq4 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq26 8 qq5 29 rfl rfl) _ (@Eq.refl (NSA.Obj.El
                                                                           (fixed ℝ)) qq5) qq55
                                                                         have qq57 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq52
                                                                         have qq58 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq56
                                                                         have qq59 := Tropic.Mag.plus _ _ _ _ qq43 _ (Tropic.Mag.plus _ _ _ _ qq57 _ qq58)
                                                                         have qq60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq28 _ qq37) _ qq59
                                                                         have qq64 := fun (qq61 : Tropic.Good qq9 false false qq5) => have qq62 := (Tropic.Step.of_zero qq9 qq4 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq9 qq4 qq5 1
                                                                           (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq5)) qq61) :); have qq63 := (@Iff.mpr _ (Tropic.Good qq9 true true qq4) (Tropic.Op.leSub qq9 y x) qq62 :);
                                                                           (Iff.mp (Tropic.Op.ltNot qq9 x y) j qq63 :)
                                                                         have qq65 := Tropic.Step.prod_nz qq9 qq3 qq5 qq6 rfl qq51 qq64
                                                                         have qq66 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq9 qq26 6 qq3 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq26 8 qq5 29 rfl rfl) _ _
                                                                           (Tropic.spot_intro qq9 qq26 1 qq6 29 rfl rfl) rfl qq65
                                                                         have qq67 := Tropic.spot_intro qq9 qq26 9 ((a s)⁻¹) 29 rfl rfl
                                                                         have qq68 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq9 qq26 2 qq20 29 rfl rfl) _ _ qq67 rfl qq35
                                                                         have qq69 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq66
                                                                         have qq70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq68
                                                                         have qq76 := fun (qq71 : Tropic.Good qq9 false false (a s)⁻¹) => have qq72 := (Iff.mpr qq30 (@Iff.mpr _ _ (Tropic.Step.pow_zero_link qq9 qq20 qq2 2 rfl) (@Iff.mp _ _
                                                                           (@Tropic.Step.inv_good qq9 qq20 _ rfl _ _) qq71)) :); have qq73 := (Iff.mp (Tropic.Step.inv_good qq9 qq2 qq21 rfl true true) (Tropic.Step.of_zero _ _ true qq72) :);
                                                                           have qq74 := (Iff.mp (Tropic.Step.pow_odd qq9 qq20 qq2 1 rfl true) qq73 :);
                                                                           (@Iff.mp (0 < qq20) (¬Tropic.Good qq9 true true qq20) (Tropic.Op.ltNot qq9 qq11 qq20) (HB.a_pos (I s)) qq74 :)
                                                                         have qq77 := Tropic.Mag.weak _ _ _ _ _ _ qq67 _ _ (Tropic.spot_intro qq9 qq26 0 qq18 29 rfl rfl) (And.left (@And.right _ _ hs)) qq76 (Tropic.Mag.rootMark qq9
                                                                           (Scale.v G))
                                                                         have qq78 := Tropic.Mag.weak _ _ _ _ _ _ qq44 _ _ (Tropic.spot_intro qq9 qq26 0 qq18 29 rfl rfl) (And.right (@And.right _ _ hs)) qq47 (Tropic.Mag.rootMark qq9
                                                                           (Scale.v G))
                                                                         have qq80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq26 12 qq22 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq26 10 x 29 rfl rfl) _ _
                                                                           (Tropic.spot_intro qq9 qq26 2 qq20 29 rfl rfl) (Tropic.Op.subRow qq9 qq20 x)
                                                                         have qq81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 qq26 _ (@Tropic.Lin.radd qq9 qq26 qq4 _ (Tropic.spot_intro qq9 qq26 7 qq4 29 rfl rfl) x _
                                                                           (@Tropic.spot_intro qq9 qq26 10 x 29 rfl rfl) y _ (@Tropic.spot_intro qq9 qq26 11 y 29 rfl rfl) (@Tropic.Op.subRow qq9 y x))) _ qq80
                                                                         have qq82 := Tropic.spot_intro qq9 qq26 14 (HB.b (I s)) 29 rfl rfl
                                                                         have qq83 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq26 13 qq23 29 rfl rfl) _ _ qq82 _ _ (Tropic.spot_intro qq9 qq26 11 y 29 rfl rfl) (Tropic.Op.subRow qq9 y
                                                                           (HB.b (I s)))
                                                                         have qq84 := Tropic.spot_intro qq9 qq26 15 (2 * a s) 29 rfl rfl
                                                                         have qq85 := Tropic.Op.scaleMul qq9 2 qq20 (2 * a s) 1 2 rfl (Tropic.Op.castRow qq9 2)
                                                                         have qq86 := Tropic.Lin.rscale _ _ _ _ qq84 _ _ (Tropic.spot_intro qq9 qq26 2 qq20 29 rfl rfl) _ _ qq85
                                                                         have qq87 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq26 16 qq25 29 rfl rfl) _ _ qq84 _ _ qq82 (Tropic.Op.subRow qq9 (HB.b (I s)) (2 * a s))
                                                                         have qq88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq86) _ qq87
                                                                         have qq89 := Tropic.Lin.rzPlus _ _ _ qq81 _ (Tropic.Lin.rzPlus _ _ _ qq83 _ qq88)
                                                                         have qq92 := @Iff.mp _ (Tropic.Good qq9 true true qq22) (Tropic.Op.leSub qq9 qq20 x) i
                                                                         have qq93 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq9 qq26 12 qq22 29 rfl rfl) qq92
                                                                         have qq94 := @Iff.mp _ (Tropic.Good qq9 true true qq23) (Tropic.Op.leSub qq9 y (HB.b (I s))) k
                                                                         have qq95 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq9 qq26 13 qq23 29 rfl rfl) qq94
                                                                         have qq96 := @Iff.mp _ (Tropic.Good qq9 true true qq25) (Tropic.Op.leSub qq9 (HB.b (I s)) (2 * a s)) (Params.b_le s)
                                                                         have qq97 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq9 qq26 16 qq25 29 rfl rfl) qq96
                                                                         have qq98 := Tropic.Lin.plus qq9 qq26 true qq4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) qq95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) qq97
                                                                         have qq99 := Tropic.Lin.plus qq9 qq26 true qq4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) qq93 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))) qq98
                                                                         have qq102 := fun (qq100 : Tropic.Good qq9 true true qq4) => Iff.mp (Tropic.Op.ltNot qq9 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub qq9 y x) qq100)
                                                                         have qq104 := fun (qq79 : ¬Tropic.Cmp qq9 (Tropic.Step.two qq9) qq4 qq20) => have qq90 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                           (Tropic.spot_intro qq9 qq26 2 qq20 29 rfl rfl) qq79 :); have qq91 := (Tropic.Lin.plus qq9 qq26 true qq4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 15)) 1) (Tropic.Pack.swap
                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 15)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))))) (Tropic.Lin.ofZero _ _ true qq4 _ qq89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) qq90 :);
                                                                           (Tropic.Lin.finish qq9 qq26 true qq4 true (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro qq9 qq26 7 qq4 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 10)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 10)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot
                                                                              (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                              (Tropic.Pack.spot (Nat.pow 29 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))))) (Tropic.Lin.plus _ _ _ _ _ qq91 _ qq99) 0
                                                                              (@Tropic.checked qq9 qq26 _ 29 rfl rfl) qq102 :)
                                                                         have qq105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq26 7 qq4 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq26 2 qq20 29 rfl rfl)
                                                                           (Classical.byContradiction qq104) qq55 (Tropic.Mag.twoMark qq9 (Scale.v G))
                                                                         have qq106 := Tropic.Mag.plus _ _ _ _ qq78 _ (Tropic.Mag.times _ _ _ _ qq105 2)
                                                                         have qq107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq70) _ (Tropic.Mag.plus _ _ _ _ qq77 _ qq106)
                                                                         have qq108 := Tropic.checked qq9 qq26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                           (Tropic.Pack.spot (Nat.pow 29 2)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                                           (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 7)) 2) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot
                                                                           (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 9))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) 2)))))) 29 rfl rfl
                                                                         have qq110 := fun (qq1 : ¬Scale.Mod G qq6) => have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq26 0 qq18 29 rfl rfl) _ _
                                                                           (Tropic.spot_intro qq9 qq26 1 qq6 29 rfl rfl) qq1 qq19 _ (Tropic.Mag.plus _ _ _ _ qq60 _ qq107) qq108 :); (Tropic.Mag.finish _ _ qq109 :)
                                                                         exact Classical.byContradiction qq110))]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := nu (trim s x y) - mu (trim s x y) / y
     let qq3 := Slot.t s / a s ^ 3 * (y - x) ^ 2
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := qq2 - qq3
     let qq7 := max qq6 0
     let qq8 := Tropic.Step.zero qq5
     let qq9 := Tropic.Op.sub qq5 qq7 qq8
     let qq10 := Tropic.Op.sub qq5 qq7 qq6
     let qq11 : (Tropic.Basis qq5) := { base := 11, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq8) (Tropic.fork qq5 2 (fun h => qq7) (Tropic.fork qq5 3 (fun h => qq10) fun h => qq6)) }
     have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq11 0 qq9 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq11 1 qq8 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq11 2 qq7 11 rfl rfl) (Tropic.Op.subRow qq5 qq7 qq8)
     have qq13 := Tropic.Lin.ofZero _ _ false qq7 _ (Tropic.Lin.rzNeg _ _ _ qq12)
     have qq14 := Tropic.Lin.ofGood _ _ false qq7 false _ _ (Tropic.spot_intro qq5 qq11 1 qq8 11 rfl rfl) rfl
     let qq17 := Tropic.Step.one qq5
     have qq21 := fun (qq19 : Tropic.Good qq5 false false qq17) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq19)
     have qq24 := Tropic.Lin.ofZero _ _ true qq9 _ (@Tropic.Lin.rzPlus qq5 qq11 _ (@Tropic.Lin.radd qq5 qq11 qq10 _ (@Tropic.spot_intro qq5 qq11 3 qq10 11 rfl rfl) qq6 _ (@Tropic.spot_intro qq5 qq11 4 qq6 11 rfl rfl) qq7 _
       (Tropic.spot_intro qq5 qq11 2 qq7 11 rfl rfl) (@Tropic.Op.subRow qq5 qq7 qq6)) _ (Tropic.Lin.rzNeg _ _ _ qq12))
     have qq25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq8)
     have qq26 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq5 qq11 1 qq8 11 rfl rfl) qq25
     have qq27 := Tropic.Lin.plus qq5 qq11 true qq9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) qq24 (Tropic.Pack.spot (Nat.pow 11 1)) qq26
     have qq28 := @Iff.mp _ (Tropic.Good qq5 true true qq6) (Tropic.Op.leSub qq5 qq2 qq3) q
     have qq29 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq5 qq11 4 qq6 11 rfl rfl) qq28
     have qq39 := fun (qq23 : ¬Tropic.Good qq5 false false qq9) => have qq31 := (fun (qq30 : ¬Tropic.Good qq5 false false qq10) => qq23 (Tropic.Op.maxComp qq5 qq6 qq8 qq30) :); have qq32 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction qq31) :); have qq33 := (Tropic.Lin.ofGood qq5 qq11 true qq9 true qq10 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro qq5 qq11 3 qq10 11 rfl rfl) qq32 :);
       have qq34 := (Tropic.Lin.plus qq5 qq11 true qq9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) qq29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) qq33 :); have qq37 := (fun (qq35 : Tropic.Good qq5 true true qq9) =>
       have qq36 := (Tropic.Step.sign_zero _ qq9 (Tropic.Op.maxY qq5 qq6 qq8) qq35 :); (qq23 qq36 :) :);
       (Tropic.Lin.finish qq5 qq11 true qq9 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro qq5 qq11 0 qq9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
          (Tropic.Lin.plus _ _ _ _ _ qq27 _ qq34) 0 (@Tropic.checked qq5 qq11 _ 11 rfl rfl) qq37 :)
     have qq45 := fun (qq1 : ¬AlmostLE (Scale.v G) qq2 qq3) => have qq18 := (fun (qq16 : ¬Tropic.Cmp qq5 (Scale.v G) qq17 qq7) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq16) :); have qq22 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq18) qq21 :); have qq41 := (fun (qq15 : Tropic.Cmp qq5 (Tropic.Step.two qq5) qq7 qq9) => Tropic.Step.cmp_link _ _ _ _ qq15 qq22 (Classical.byContradiction qq39) :);
       have qq42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq11 0 qq9 11 rfl rfl) qq41 :); have qq43 := (Tropic.Lin.plus qq5 qq11 false qq7 (Tropic.Pack.spot (Nat.pow 11 1)) qq14 (Tropic.Pack.spot
       (Nat.pow 11 0)) qq42 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq13 _ qq43) 0 (@Tropic.checked qq5 qq11 _ 11 rfl rfl) qq22 :)
     exact Classical.byContradiction qq45)
  have v := step _ h
  rw [r] at v
  unfold Scale.res'
  linarith only [v,mul_le_mul_of_nonneg_left u hd]

end Slot

end OAI.NumberTheory.RankCircuits.Square
