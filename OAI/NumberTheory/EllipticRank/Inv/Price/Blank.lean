-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Bounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Tape

/-- One slot; one start depth. -/
@[implicit_reducible]
def peg (α : W → Type) (u : W) (a : ℝ) {P : Ports} : Block α P :=
  (step (.single α u) a).block

theorem blank_peg (c : Ctx α) (s : c.I → ℝ) (P : Ports) :
    (blank c s : Tape c P).block.Same
      (.pi (fun i => peg α (c.slot i) (s i))) := by
  let A (i : c.I) : Block α P := peg α (c.slot i) (s i)
  let r : c.Reindex (Block.pi A).c :=
    ⟨(⟨fun i => ⟨i,()⟩,fun i => i.1,fun _ => rfl,fun _ => rfl⟩ :
      c.I ≃ (Block.pi A).c.I),
      c.symbols,fun _ => rfl,fun _ _ => rfl⟩
  have h : (Block.pi A).t = 0 :=
    Finset.sum_eq_zero (f := fun i => (A i).t.pull
      (fun x : (Block.pi A).c.Ω => x i)) fun _ _ => rfl
  exact Block.Same.of_eq r (fun _ => rfl) (show 0 = (Block.pi A).t.pull r.b by rw [h]; rfl)

end Tape

end OAI.NumberTheory.EllipticRank.Gems
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w)
include hw

/-- Pay by slot rates plus errors for bounded starts. -/
theorem blank_bound (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    (s : c.I → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    w.q.fare none (.blank c s) ≤ ∑ i, (s i * wrate (c.slot i) + werr (c.slot i)) := by
  have r := Tape.blank_peg c s Clock.dry
  apply le_trans (hw.cold_same r).le
  exact (hw.cold_pi _ (h.of_bag r.symm.bag)).trans
    (Finset.sum_le_sum fun i _ => hw.rate _ (h.slot i) _ (hs i))

theorem step_unit (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    (a : ℝ) (ha : |a| ≤ 1) :
    w.q.fare none (.step c a) ≤ a * c.total wrate + c.total werr := by
  unfold SlotList.total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact hw.blank_bound _ h _ (fun _ => ha)

theorem step_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (a : ℝ) :
    w.q.fare none (.step c a) ≤ a * c.total wrate + |a| * c.total werr := by
  obtain ⟨d,hd,e⟩ : ∃ d : ℝ, |d| ≤ 1 ∧ |a| * d = a := by
    rcases le_total 0 a with u|u
    · exact ⟨1,by simp,by rw [abs_of_nonneg u,mul_one]⟩
    · exact ⟨-1,by simp,by rw [abs_of_nonpos u]; simp⟩

  have f := (hw.core _ h).fare_step _ d (abs_nonneg a)
  rw [e] at f
  rw [f]
  exact (mul_le_mul_of_nonneg_left (hw.step_unit c h d hd) (abs_nonneg a)).trans
    (by rw [mul_add, ← mul_assoc, e])

/-- For synchronized starts: scale the bound, and stitch with opposite step for lower bound. -/
theorem step_range (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (a : ℝ) :
    |w.q.fare none (.step c a) - a * c.total wrate| ≤ |a| * c.total werr := by
  have j := hw.core _ h
  have t := j.merge (v := none) (Tape.step_stitch c a (-a) 0 (add_neg_cancel a).ge)
  rw [show Tape.step (P := P.K.ports none) c 0 = 0 from rfl,j.fare_zero] at t
  have lo := hw.step_upper c h (-a)
  rw [abs_neg] at lo
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Db.fare w.q none (Tape.step c a)
   let q3 := SlotList.total c.toSlotList wrate
   let q4 := q2 - a * q3
   let q5 := |q4|
   let q6 := SlotList.total c.toSlotList werr
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 := |q4|
   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q8 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL a _ _ _ 1 q10) (@Eq.refl Bool true)
   have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 a) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q11
   let q13 := RankCircuits.Cash.Proof.pre a 1 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q14) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q16 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q17
   let q19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q20 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q22 := RankCircuits.Cash.Proof.node q19 q21
   let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 q18 (@RankCircuits.Cash.Proof.ajs ℝ q8 q22 q23)
   have q26 := fun (q7 : q9 = q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q24 q7
   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q33 := @RankCircuits.Cash.Proof.both ℝ _ q19 q21 q31 q32 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q28 q29 q30
   let q34 := RankCircuits.Cash.Proof.node q31 q32
   have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q33) q18 (@RankCircuits.Cash.Proof.ajs ℝ q8 q34 q23)
   have q37 := fun (q27 : q9 = -q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q35 q27
   have q38 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q4)
   have q40 := @RankCircuits.Cash.Proof.epsL ℝ q8 (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (|a|) _ _ _ 1 q40) (@Eq.refl Bool true)
   have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (|a|)) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q41
   have q43 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q42 (@RankCircuits.Cash.Proof.aj ℝ _ q31 _)
   have q44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q29
   have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ q32)
   have q46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 (step_upper hw _ h a)
   let q47 := RankCircuits.Cash.Proof.pre |a| 1 (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps)
   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q50 := @RankCircuits.Cash.Proof.aj ℝ q8 q49 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q48) q50
   let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q54 := @RankCircuits.Cash.Proof.left1 ℝ _ q31 q53 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47) RankCircuits.Cash.Proof.z q31 q48 (@RankCircuits.Cash.Proof.azr ℝ q8 q31)
   have q55 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.aj ℝ q8 q31 q32)
   have q56 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.aj ℝ q8 q49 q34)
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q33 q30
   have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q2 _ q21 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q21 _)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q30) (@RankCircuits.Cash.Proof.azr ℝ _ _)) t
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 a) q64
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL a _ _ _ 1 q10) rfl
   have q67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q66
   have q68 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q67 q42 (@RankCircuits.Cash.Proof.aj ℝ q8 q19 q53)
   have q69 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.fare w.q none (Tape.step c (-a)))
   let q70 := RankCircuits.Cash.Proof.pre (Db.fare w.q none (Tape.step c (-a))) 1 RankCircuits.Cash.Proof.eps
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q19 q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
   have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 (RankCircuits.Cash.Proof.normNeg _ _ _ q69 q71) q72
   have q74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q73 lo
   have q75 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q63 q74 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ q21 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q21 _ _ _ q21 q71 (@RankCircuits.Cash.Proof.azr ℝ _ q21))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q21))
   have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q77 := @RankCircuits.Cash.Proof.right1 ℝ _ q19 q53 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47) RankCircuits.Cash.Proof.z q19 q76 (@RankCircuits.Cash.Proof.azr ℝ q8 q19)
   have q78 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.aj ℝ q8 q19 q21)
   have q79 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.aj ℝ q8 q49 q22)
   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q81 q30
   have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q82 q30
   have q85 := fun (q1 : ¬q5 ≤ |a| * q6) => have q52 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q57 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q46 q52 q56 :); have q61 := (fun (q39 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q23 q22)) =>
     have q60 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q57 q59 :); (RankCircuits.Cash.Proof.hfalse q60 :) :); have q62 := (Or.resolve_left (Or.imp q26 q37 (And.right (And.right q38))) q61 :);
     have q80 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q52 q75 q79 :); have q84 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 q80 q83 :); (RankCircuits.Cash.Proof.hfalse q84 :)
   exact Classical.byContradiction q85)

theorem tap_nn (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (f : c.Ω → X) (a : ℝ) :
    0 ≤ w.q.fare v (.tap c a f) :=
  (hw.core _ h).fare_zero v ▸ hw.invariant.fare_mono (Tape.zero_le_tap c a f)

/-- Hot price no greater than cold for a tap. -/
theorem tap_cool (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (f : c.Ω → X) (a : ℝ) :
    w.q.fare v (.tap c a f) ≤ w.q.fare none (.tap c a f) := by
  have j := hw.core _ h
  have t := j.merge (v := v) (Tape.tap_stitch a f)
  rwa [j.fare_zero,zero_add] at t

theorem tap_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) (a : ℝ) (ha : 0 ≤ a) :
    w.q.fare none (.tap c a f) ≤ a * (c.total wrate + c.total werr) := by
  have s := hw.step_upper c h a
  rw [abs_of_nonneg ha,← mul_add] at s
  refine (hw.invariant.fare_mono ?_).trans s
  rw [Tape.tap_scene]
  exact Test.add_le.mpr ⟨(Tape.step_le c 0).trans
    ((Test.exact_mono ha).trans (Tape.step_read ..)),Tape.step_read ..⟩

theorem ent_nn (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) :
    0 ≤ w.q.ent c f :=
  hw.tap_nn c h none f 1

theorem ent_upper (c : Ctx P.W.Sym) (h : w.Has c.toSlotList)
    {X : Type} (f : c.Ω → X) :
    w.q.ent c f ≤ c.total wrate + c.total werr :=
  (hw.tap_upper c h f 1 zero_le_one).trans_eq (one_mul _)

theorem ent_full (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) :
    |w.q.ent c id - c.total wrate| ≤ c.total werr := by
  apply abs_le.mpr
  constructor
  · have lo := (abs_le.mp (hw.step_range c h 1)).1
    rw [one_mul,abs_one,one_mul] at lo
    have up : w.q.fare none (.step c 1) ≤ w.q.fare none (.tap c 1 id) :=
      hw.invariant.fare_mono ((Tape.step_le ..).trans (Tape.tap_read ..))

    exact lo.trans (sub_le_sub up le_rfl)
  · exact sub_le_iff_le_add'.mpr (hw.ent_upper c h id)

/-- Full bundle entropy within summed error of summed rate. -/
theorem full_range {α : Shape P.g} (x : Bundle P.W α) (h : w.Has x.slots) :
    |w.q.full x - wr x| ≤ we x :=
  hw.ent_full x.ctx h

theorem rate_range (s : P.W.Slot) (h : w.Has (.single s)) :
    |w.q.rate s - wrate s| ≤ werr s := by
  have t := hw.ent_full (.single _ s) h
  rw [Ctx.slots_single,SlotList.total_single,SlotList.total_single] at t
  exact t

theorem rate_nn (s : P.W.Slot) (h : w.Has (.single s)) :
    0 ≤ w.q.rate s :=
  hw.ent_nn _ h id

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
