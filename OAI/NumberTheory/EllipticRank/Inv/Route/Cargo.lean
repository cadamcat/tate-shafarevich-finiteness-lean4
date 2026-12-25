-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Game.Play

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P) in abbrev Cargo := Multiset P.C.Tok

def volume : P.Cargo →+ ℝ := dot fun t => t.shape.vol

theorem volume_mono : Monotone (volume (P := P)) :=
  dot_mono fun t => t.shape.vol_nonneg

theorem volume_nn (a : P.Cargo) : 0 ≤ volume a :=
  dot_nn fun t _ => t.shape.vol_nonneg

theorem volume_bundle {α} (a : Bundle P.C.tokens α) :
    volume a.l.bag = α.vol :=
  (dot_bag ..).trans a.vol.symm

theorem Trade.volume (t : P.Trade) : volume t.input.bag = t.vol :=
  dot_bag ..

namespace Book

/-- Supported on cabinet tokens. -/
def On (B : P.Book) (a : P.Cargo) : Prop :=
  ∀ t ∈ a, t ∈ B.tokens

variable {B : P.Book} {a b : P.Cargo}

theorem On.sub (h : B.On b) (e : a ≤ b) : B.On a :=
  fun _ m => h _ (Multiset.mem_of_le e m)

theorem On.add (h : B.On a) (g : B.On b) : B.On (a+b) :=
  fun t m => (Multiset.mem_add.mp m).elim (h t) (g t)

theorem on_zero : B.On 0 := by simp [On]

theorem On.copies (h : B.On a) (n : ℕ) : B.On (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact on_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem on_bag {l} : B.On (SlotList.bag l) ↔ l.All (· ∈ B.tokens) :=
  (l.all_bag _).symm

theorem Job.out_vol {fast} (j : B.Job fast) :
    volume j.trade.output.bag = volume j.trade.input.bag := by
  cases j with
  | reset x y => exact (volume_bundle y).trans (volume_bundle x).symm
  | split f =>
    change volume ((SlotList.single f.k).prod (.single f.i)).bag = volume f.src.bag
    simp only [volume,dot_bag,SlotList.total_prod,SlotList.total_single]
    exact f.vol.symm.trans (SlotList.vol_bundle _ _)

namespace Play

variable (r : B.Play)

/-- Input cargo for a job pool. -/
def load (fast : Bool) : P.Cargo :=
  (SlotList.pi fun i => ((r.job fast).slot i).trade.input).bag

/-- Output cargo for a job pool. -/
def unload (fast : Bool) : P.Cargo :=
  (SlotList.pi fun i => ((r.job fast).slot i).trade.output).bag

/-- Cargo for redemption pool. -/
def lots : P.Cargo :=
  (SlotList.pi fun i => (r.sale.slot i).trade.input).bag

/-- All inputs for one basket. -/
def demand : P.Cargo := r.load false + r.load true + r.lots

theorem load_on (f) : B.On (r.load f) :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.input (Subtype.property _))

theorem unload_on (f) : B.On (r.unload f) :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.output (Subtype.property _))

theorem lots_on : B.On r.lots :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.input (Subtype.property _))

theorem demand_on : B.On r.demand :=
  ((r.load_on _).add (r.load_on _)).add r.lots_on

private theorem bound {α : Type*} (l : SlotList α) (sz : l.size ≤ 2 * P.s.T)
    (f : α → SlotList P.C.Tok) (h : ∀ i, (f i).size ≤ P.s.M) :
    (SlotList.pi fun i => f (l.slot i)).bag.card ≤ P.s.T^2 := by
  rw [SlotList.card_bag,SlotList.size_pi]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h (l.slot i))).trans ?_
  rw [Finset.card_univ,smul_eq_mul]
  change l.size * _ ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.M
   let q3 := Scale.T P.s
   let q4 := q3 ^ 2
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Rules.castNatMul ℝ q5 (SlotList.size l) q2
   have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (SlotList.size l))
   let q8 : ℝ := Nat.cast q2
   let q9 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps
   have q10 := RankCircuits.Cash.Proof.preR q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q11
   have q13 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   let q14 : ℝ := Nat.cast q3
   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
   have q17 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 2) q16
   have q18 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q17 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q20 := RankCircuits.Cash.Proof.pre q14 2 RankCircuits.Cash.Proof.eps
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q23 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q21 q22
   have q24 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q18 q23
   have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q6 q12) q24 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q27 := RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q27) rfl
   have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q14) q28
   have q30 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q5 2 q3) q29
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q27) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q31) q32
   have q34 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size l) (2 * q3) sz
   have q35 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q36 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q35
   have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q39 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q40 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q38 q39) (Grains.Proof.head _ _ _ _ q40)
   have q42 := Grains.Proof.pre_pos _ 1 _ q41 Grains.Proof.eps_pos
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
   have q44 := RankCircuits.Cash.Proof.preR q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q27)
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q44 rfl
   let q46 := RankCircuits.Cash.Proof.pre q8 1 q27
   have q47 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q8 1 q9)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q46)
   have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q47
   have q49 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q33 q34) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q48
   have q51 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head q8 q14 1000000 _ (@Grains.Proof.tail _ q8 64 _ q40)) 1 2 _ 1 _ _ (Grains.Proof.nil q14) rfl
   have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q38 q39) (Grains.Proof.head _ _ _ _ q40) 1 0 _ 999999 q27 q20 q51 rfl
   have q53 := Grains.Proof.step _ _ _ q38 q39 0 0 _ 63999936 q46 q20 q52 rfl
   have q54 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047997952 q46 q20 q53 rfl
   have q55 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535934464 q46 q20 q54 rfl
   have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q35 0 0 _ 65535934464 q46 q20 q55 rfl
   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q58 := Grains.Proof.repay 1000000 65535934464 13 q46 q20 (RankCircuits.Cash.Proof.node q57 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q46))
     (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q59 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q5 q20) rfl
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q46) rfl
   let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q46
   have q63 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q20) q62
   have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q63
   have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58 q59 q64
   have q66 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q65 q66 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q62 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q62))
   have q68 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head q8 q14 1000000 _ (@Grains.Proof.tail _ q8 64 _ q40))
   have q69 := Grains.Proof.pre_pos _ 2 _ q68 Grains.Proof.eps_pos
   have q70 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q69 rfl
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q57
   have q72 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q20 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q73 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q57) q62
   have q74 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q72 q71) q73
   have q75 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q67 q70 q74
   have q77 := fun (q1 : ¬SlotList.size l * q2 ≤ q4) => have q26 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 (SlotList.size l * q2) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q50 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q25 q26) q49 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q76 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q75 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q62 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q57 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q20 _ _ rfl) q22) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q22) :); (RankCircuits.Cash.Proof.hfalse q76 :)
   exact Classical.byContradiction q77)

theorem load_card (f) : (r.load f).card ≤ P.s.T^2 :=
  bound _ (r.job_size f) (fun j => j.trade.input) (fun j => j.trade.in_good.1)

theorem unload_card (f) : (r.unload f).card ≤ P.s.T^2 :=
  bound _ (r.job_size f) (fun j => j.trade.output) (fun j => j.trade.out_good.1)

theorem lots_card : r.lots.card ≤ P.s.T^2 :=
  bound _ r.sale_size (fun j => j.trade.input) (fun j => j.trade.in_good.1)

theorem demand_card : r.demand.card ≤ P.s.T^3 := by
  rw [demand,Multiset.card_add,Multiset.card_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Multiset.card (load r false)
   let q3 := Multiset.card (load r true)
   let q4 := q2 + q3
   let q5 := Multiset.card (lots r)
   let q6 := q4 + q5
   let q7 := Scale.T P.s
   let q8 := q7 ^ 3
   let q9 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (Nat.cast q5)
   let q11 : ℝ := Nat.cast q2
   let q12 : ℝ := Nat.cast q3
   let q13 := RankCircuits.Cash.Proof.pre q11 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q13
   let q15 := RankCircuits.Cash.Proof.pre q12 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q16 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15
   have q17 := @RankCircuits.Cash.Proof.normAdd _ q9 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q11) (@RankCircuits.Cash.Proof.normAtom ℝ q9 q12) (@RankCircuits.Cash.Proof.aj ℝ q9 q14 q16)
   have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q9 q2 q3) q17
   let q19 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q5) (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q20 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q19
   let q21 := RankCircuits.Cash.Proof.node q14 q20
   have q22 := @RankCircuits.Cash.Proof.left0 _ q9 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q9 q14 q20) (@RankCircuits.Cash.Proof.aj ℝ q9 q21 q16)
   have q23 := @RankCircuits.Cash.Proof.normAdd _ q9 _ _ _ _ _ q18 q10 q22
   let q24 : ℝ := Nat.cast q6
   have q25 := @Eq.trans ℝ q24 (Nat.cast q4 + Nat.cast q5) (RankCircuits.Cash.Proof.node q21 q16) (@RankCircuits.Cash.Rules.castNatAdd ℝ q9 q4 q5) q23
   have q26 := @RankCircuits.Cash.Proof.epsL ℝ q9 RankCircuits.Cash.Proof.eps
   let q27 : ℝ := Nat.cast q7
   have q28 := @RankCircuits.Cash.Proof.preB _ q9 q27 _ _ _ 1 1 q26
   have q29 := @RankCircuits.Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := @RankCircuits.Cash.Proof.normPowOne _ q9 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q9 q27)
   have q31 := @RankCircuits.Cash.Proof.powDouble _ q9 _ _ _ _ q30 q29
   have q32 := @RankCircuits.Cash.Proof.preB _ q9 q27 _ _ _ 2 1 q26
   have q33 := @RankCircuits.Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   have q34 := @RankCircuits.Cash.Proof.powSucc _ q9 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q9 q27) q33
   have q35 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q9 q7 3) q34
   let q36 := RankCircuits.Cash.Proof.pre q27 (nat_lit 3) RankCircuits.Cash.Proof.eps
   let q37 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
   have q38 := @RankCircuits.Cash.Proof.ajs ℝ q9 q37 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q39 := @RankCircuits.Cash.Proof.normAdd _ q9 _ RankCircuits.Cash.Proof.eps _ _ _ q35 (@RankCircuits.Cash.Proof.normOne ℝ q9) q38
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @RankCircuits.Cash.Proof.azl ℝ q9 RankCircuits.Cash.Proof.z
   have q43 := @RankCircuits.Cash.Proof.both _ q9 _ _ _ _ _ _ _ q40 q41 q42
   let q44 : ℝ := RankCircuits.Cash.Proof.node (Nat.cast q8) RankCircuits.Cash.Proof.eps
   have q45 := @RankCircuits.Cash.Proof.normNeg _ q9 q44 _ _ q39 q43
   let q46 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q36
   let q47 := RankCircuits.Cash.Proof.node q46 q20
   have q48 := @RankCircuits.Cash.Proof.left1 _ q9 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q9 q20 q46) (@RankCircuits.Cash.Proof.aj ℝ q9 q14 q47)
   let q49 := RankCircuits.Cash.Proof.node q14 q47
   have q50 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q49
   have q51 := @RankCircuits.Cash.Proof.right1 _ q9 _ _ _ _ _ q48 q50
   let q52 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q49
   have q53 := @RankCircuits.Cash.Proof.left0 _ q9 _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.aj ℝ q9 q52 q16)
   have q54 := @RankCircuits.Cash.Proof.normSub _ q9 _ _ _ _ _ q25 q45 q53
   let q57 := q7 ^ 2
   have q58 := @RankCircuits.Cash.Proof.sendCmp ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 q57 (@load_card P B r false)
   have q59 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q9 q7 2) q31
   have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q61 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13
   have q62 := @RankCircuits.Cash.Proof.normNeg ℝ q9 q11 q14 q61 (@RankCircuits.Cash.Proof.normAtom ℝ q9 q11) q60
   let q63 := RankCircuits.Cash.Proof.pre q27 (nat_lit 2) RankCircuits.Cash.Proof.eps
   let q64 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q63
   have q65 := @RankCircuits.Cash.Proof.normSub _ q9 _ _ _ _ _ q59 q62 (@RankCircuits.Cash.Proof.aj ℝ q9 q64 q61)
   have q66 := @RankCircuits.Cash.Proof.certify _ q9 _ _ _ _ q65 q58
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q64
   have q68 := @RankCircuits.Cash.Proof.left0 ℝ q9 q14 q47 q61 RankCircuits.Cash.Proof.z q47 q60 (@RankCircuits.Cash.Proof.azl ℝ q9 q47)
   let q69 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q64
   have q70 := @RankCircuits.Cash.Proof.both _ q9 _ _ _ _ _ _ _ q67 q68 (@RankCircuits.Cash.Proof.aj ℝ q9 q69 q47)
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q69 q47) q16
   have q72 := @RankCircuits.Cash.Proof.left0 _ q9 _ _ _ _ _ q70 q71
   have q74 := @RankCircuits.Cash.Proof.sendCmp ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q5 q57 (@lots_card P B r)
   have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := @RankCircuits.Cash.Proof.normNeg _ q9 _ _ _ q10 q75
   let q77 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q19
   have q78 := @RankCircuits.Cash.Proof.normSub _ q9 _ _ _ _ _ q59 q76 (@RankCircuits.Cash.Proof.aj ℝ q9 q64 q77)
   have q79 := @RankCircuits.Cash.Proof.certify _ q9 _ _ _ _ q78 q74
   have q80 := @RankCircuits.Cash.Proof.left1 ℝ q9 q46 q20 q77 RankCircuits.Cash.Proof.z q46 q75 (@RankCircuits.Cash.Proof.azr ℝ q9 q46)
   have q81 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q63 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q82 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q63
   have q83 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q82
   have q84 := @RankCircuits.Cash.Proof.left1 _ q9 _ _ _ _ _ q81 q83
   let q85 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q82
   have q86 := @RankCircuits.Cash.Proof.both _ q9 _ _ _ _ _ _ _ q84 q80 (@RankCircuits.Cash.Proof.aj ℝ q9 q85 q46)
   have q87 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.node q85 q46) q16
   have q88 := @RankCircuits.Cash.Proof.left0 _ q9 _ _ _ _ _ q86 q87
   have q90 := @RankCircuits.Cash.Proof.sendCmp ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 q57 (@load_card P B r true)
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q92 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q15
   have q93 := @RankCircuits.Cash.Proof.normNeg ℝ q9 q12 q16 q92 (@RankCircuits.Cash.Proof.normAtom ℝ q9 q12) q91
   have q94 := @RankCircuits.Cash.Proof.normSub _ q9 _ _ _ _ _ q59 q93 (@RankCircuits.Cash.Proof.aj ℝ q9 q64 q92)
   have q95 := @RankCircuits.Cash.Proof.certify _ q9 _ _ _ _ q94 q90
   have q96 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q63 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   let q97 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 0 } q63
   have q98 := @RankCircuits.Cash.Proof.aj ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q97
   have q99 := @RankCircuits.Cash.Proof.left1 _ q9 _ _ _ _ _ q96 q98
   let q100 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q97
   have q101 := @RankCircuits.Cash.Proof.left0 _ q9 _ _ _ _ _ q99 (@RankCircuits.Cash.Proof.aj ℝ q9 q100 q46)
   let q102 := RankCircuits.Cash.Proof.node q100 q46
   have q103 := @RankCircuits.Cash.Proof.both _ q9 _ _ _ _ _ _ _ q101 q91 (@RankCircuits.Cash.Proof.azr ℝ q9 q102)
   have q105 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q106 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q105
   have q107 := Grains.Proof.lower _ _ _ q106 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q108 := Grains.Proof.lower _ _ _ q107 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q109 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q110 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q111 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q108 q109) (Grains.Proof.head _ _ _ _ q110)
   have q112 := Grains.Proof.step _ _ _ q111 (@Grains.Proof.head _ q27 1000000 _ (@Grains.Proof.tail _ _ 64 _ q110)) 2 3 _ 1 _ _ (Grains.Proof.nil q27) rfl
   have q113 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q108 q109) (Grains.Proof.head _ _ _ _ q110) 0 0 _ 1000000 q63 q36 q112 rfl
   have q114 := Grains.Proof.step _ _ _ q108 q109 0 0 _ 64000000 q63 q36 q113 rfl
   have q115 := Grains.Proof.step _ _ _ q107 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000 q63 q36 q114 rfl
   have q116 := Grains.Proof.step _ _ _ q106 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 q63 q36 q115 rfl
   have q117 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536000000 q63 q36 q116 rfl
   let q118 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q63
   have q119 := Grains.Proof.repay 1000000 65536000000 13 q63 q36 (RankCircuits.Cash.Proof.node q118 q37) (Grains.Proof.b_one 1000000 rfl) q117 (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.aj ℝ q9 q118 q37)
   have q120 := @RankCircuits.Cash.Proof.hpos ℝ q9 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q121 := @RankCircuits.Cash.Proof.mLeaf _ q9 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q63) rfl
   have q122 := @RankCircuits.Cash.Proof.mLeaf _ q9 _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q9 q36) rfl
   let q123 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 0 } q63
   let q124 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 999999999999999999999999999999999999999999999999999999999999999999999999999999 } q36
   have q125 := @RankCircuits.Cash.Proof.mulL _ q9 _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ q9 q123 q124)
   have q126 := @RankCircuits.Cash.Proof.hmul _ q9 _ _ _ _ _ q119 q120 q125
   have q127 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q128 := @RankCircuits.Cash.Proof.ajs ℝ q9 q123 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   let q129 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q123
   have q130 := @RankCircuits.Cash.Proof.left0 _ q9 _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.aj ℝ q9 q129 q124)
   have q131 := @RankCircuits.Cash.Proof.hadd _ q9 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q126 q127 q130
   have q132 := Grains.Proof.lower _ _ _ q111 (@Grains.Proof.head _ q27 1000000 _ (@Grains.Proof.tail _ _ 64 _ q110))
   have q133 := Grains.Proof.pre_pos _ 3 _ q132 Grains.Proof.eps_pos
   have q134 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q133 rfl
   have q135 := @RankCircuits.Cash.Proof.aLeaf ℝ q9 q36 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q136 := @RankCircuits.Cash.Proof.left1 _ q9 _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.aj ℝ q9 q129 q37)
   have q137 := @RankCircuits.Cash.Proof.hadd _ q9 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q131 q134 q136
   have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q63 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q140 := @RankCircuits.Cash.Proof.both _ q9 _ _ _ _ _ _ _ q138 q139 q42
   have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @RankCircuits.Cash.Proof.both ℝ q9 q100 q46 q129 q37 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q140 q141 q42
   have q144 := fun (q1 : ¬q6 ≤ q8) => have q55 := (@RankCircuits.Cash.Proof.sendGap ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) q8 q6 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q56 := (@RankCircuits.Cash.Proof.certify ℝ q9 RankCircuits.Cash.Proof.Kind.ge q44 q24 (RankCircuits.Cash.Proof.node q52 q16) q54 q55 :); have q73 := (@RankCircuits.Cash.Proof.hadd _ q9 _ _ _ _ _ q56 q66 q72 :);
     have q89 := (@RankCircuits.Cash.Proof.hadd _ q9 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q73 q79 q88 :); have q104 := (@RankCircuits.Cash.Proof.hadd _ q9 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q89 q95 q103 :);
     have q143 := (@RankCircuits.Cash.Proof.hadd ℝ q9 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt q102 (RankCircuits.Cash.Proof.node q129 q37) RankCircuits.Cash.Proof.z q104 q137 q142 :);
     (@RankCircuits.Cash.Proof.hfalse _ q9 q143 :)
   exact Classical.byContradiction q144)

theorem dot_demand (h : P.Heights) :
    dot h r.demand = r.total (fun t => t.input.total h) := by
  simp only [demand,map_add,load,lots,dot_bag,SlotList.total_pi]
  exact (r.breakdown fun t => t.input.total h).symm

theorem demand_vol : volume r.demand ≤ r.bulk :=
  (r.dot_demand _).trans_le r.vol_le

theorem unload_eq (f) : volume (r.unload f) = volume (r.load f) := by
  rw [load,unload,SlotList.bag_pi,SlotList.bag_pi,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => Job.out_vol _)

theorem unloads : volume (r.unload false + r.unload true) ≤ r.bulk := by
  rw [map_add,unload_eq,unload_eq,← map_add]
  exact (volume_mono (a := _) (b := r.demand) le_self_add).trans r.demand_vol

/-- Debit via demand and discounted unloads. -/
theorem debts_eq (h : P.Heights) :
    r.debts h = dot h r.demand - (dot h (r.unload false) + (1-P.s.disc) * dot h (r.unload true)) := by
  rw [debts]; unfold Trade.debt Basket.total
  rw [dot_sub,dot_demand]
  refine congrArg (_ - ·) ?_
  rw [r.dot_pools]
  have jobs (f) : (r.job f).total (fun j => j.trade.payout * j.trade.output.total h) =
      (if f then 1-P.s.disc else 1) * dot h (r.unload f) := by
    rw [unload,dot_bag,SlotList.total_pi,Finset.mul_sum]
    have key (f) (j : B.Job f) : j.trade.payout = (if f then 1-P.s.disc else 1) := by
      cases f <;> cases j <;> rfl
    exact Finset.sum_congr rfl (fun i _ => congrArg (· * _) (key f _))
  have sold : r.sale.total (fun j => j.trade.payout * j.trade.output.total h) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    change 1 * (SlotList.nil _).total h = 0
    rw [SlotList.total_nil,mul_zero]
  rw [jobs,jobs,sold]
  simp

end Play
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
