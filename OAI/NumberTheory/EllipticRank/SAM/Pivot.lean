-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Barrier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Barrier

namespace Std
variable {L : ℕ}

def start (b : Fin L → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => start b t + (if h : t < L then if b ⟨t,h⟩ then 2^(L-(t+1)) else 0 else 0)

theorem bounds (b : Fin L → Bool) {s t : ℕ} (h : s ≤ t) (w : t ≤ L) :
    start b s ≤ start b t ∧ start b t + 2^(L-t) ≤ start b s + 2^(L-s) := by
  induction t,h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ t _ ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    rw [show L-t=L-(t+1)+1 by omega,pow_succ] at y
    rw [start]; split_ifs <;> omega

theorem causal (b b' : Fin L → Bool) (t : ℕ)
    (h : ∀ i : Fin L, i.val < t → b i = b' i) : start b t = start b' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [start,start,ih (fun _ l => h _ (by omega))]
    split <;> simp [h]

def target (b : Fin L → Bool) : Fin (2^L) :=
  ⟨start b L, by simpa [start] using (bounds b (Nat.zero_le L) le_rfl).2⟩

def pivot (b : Fin L → Bool) (t : ℕ) : Fin (2^L) :=
  ⟨(start b t + 2^(L-(t+1)) - 1) % _, Nat.mod_lt _ (by positivity)⟩

theorem hit (b b' : Fin L → Bool) (t : ℕ)
    (h : ∀ i : Fin L, i.val < t → b' i = b i) (l : t < L) :
    b ⟨t,l⟩ = true ↔ (pivot b' t).val < (target b).val := by
  obtain ⟨_,u⟩ := bounds b (Nat.zero_le t) l.le
  simp only [start,Nat.sub_zero,zero_add] at u
  rw [show L-t=L-(t+1)+1 by omega,pow_succ] at u
  have : 0 < 2^(L-(t+1)) := by positivity
  have v := bounds b (show t+1 ≤ L from l) le_rfl
  rw [start,dif_pos l,Nat.sub_self,pow_zero] at v
  unfold pivot target; dsimp
  rw [causal b' b t h,Nat.mod_eq_of_lt (by omega)]
  cases e : b ⟨t,l⟩ <;> simp [e] at v ⊢ <;> omega

end Std

variable {I J A : NSA.Obj.{0}}

abbrev SplitDeck (L : ℕˢ) (J A : NSA.Obj.{0}) := Deck L (Ticket ((2:ℕˢ)^L) J A)

def hit {L : ℕˢ} (x : SplitDeck L J A) : HFin ((2:ℕˢ)^L) :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast
    (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin
    (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) => Fin (OfNat.ofNat (nat_lit 2) ^ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun
    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) =>
    Std.target fun (i : Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) => (delta% (delta% ((delta% ρ.2) i).1).1)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun
    (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))
    (SplitDeck L J A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty L) J) A) x) (HFin (OfNat.ofNat (nat_lit 2) ^ L)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q18 : (NSA.Obj.El (fixed ℕ)) := 2 ^ L
       have q53 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q1) q14 :); have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 L q2) =>
         have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ (HFin L) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push q1 _ _ _ _ L _ q2
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ ((fun i =>
         Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
         (HFin q18) _ (fun i => Fin (Nat.cast 2 ^ q2 i) :) (@Transfer.Prog.models_empty q1) q20 :); have q49 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q22 (@Transfer.tr_std q1 Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q4 i × Bool) q21 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :);
         have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Trail q18 J) _ (fun i => Fin (Nat.cast 2 ^ q2 i) → q4 i × Bool :) (@Transfer.Prog.models_empty q1) q26 :); have q47 := (fun (q7 : ShelfModel.Sample → Type)
         (q8 : Rep q1 A q7) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ q7 q27 q8 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ (W q18 J A) _ (fun i => (Fin (Nat.cast 2 ^ q2 i) → q4 i × Bool) × q7 i :) q15 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ (Ticket q18 J A) _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 i) → q4 i × Bool) × q7 i :) q11 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q45 := (fun (q34 : Reidx q1)
         (q35 : ((i : ShelfModel.Sample) → Fin (q2 (q34.run i)) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q34.run i)) → q4 (q34.run i) × Bool) × q7 (q34.run i) :)) (q36 : Rep q34.stage x q35) => have q37 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q2 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q3 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q34.run i)) q37
         (Rep.reidx q5 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q7 (q34.run i)) q38 (Rep.reidx q8 q34) :); have q40 := (Transfer.Prog.models_push _ ((fun ρ => Fin ρ.1.1.2 → (Bool × Bool) × (Fin
         (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type → Type)) :) (SplitDeck L J A) _ x _ q35 q39 q36 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
         (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q3 q34)) :);
         have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ ((fun i => Nat.cast 2 ^ q2 (q34.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q34.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.fits _ ((fun ρ => Fin (2 ^ ρ.1.1.1.2) : ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → (Bool × Bool) × (Fin
         (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2) → Type :)) :) (fun ρ => Std.target fun i => (ρ.2 i).1.1) _ (HFin q18) _ q40 q43 :); (Transfer.doneBase q34.stage _ q44 :) :); (Transfer.discharge _ _
         (SplitDeck L J A) _ _ q33 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
       exact Transfer.doneClose _ _ q53))

def pivot {L : ℕˢ} (x : SplitDeck L J A) (t : ℕˢ) : HFin ((2:ℕˢ)^L) :=
  Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast
    (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) × ℕ) (fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin
    (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) × ℕ) => Fin (OfNat.ofNat
    (nat_lit 2) ^ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast
    (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) × ℕ) => Std.pivot (fun (i : Fin (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) =>
    (delta% (delta% ((delta% (delta% ρ.1).2) i).1).1)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast
    (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin
    (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun
    (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (delta% (delta% (delta% ρ.1).1).2) → (Bool × Bool) × (Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% ρ.1).1).2)) → (delta% (delta% ρ.1).2) × Bool) × (delta% ρ.2))
    (SplitDeck L J A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty L) J) A) x) t) (HFin (OfNat.ofNat (nat_lit 2) ^ L)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q18 : (NSA.Obj.El (fixed ℕ)) := 2 ^ L
       have q58 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q1) q14 :); have q56 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 L q2) =>
         have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ (HFin L) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push q1 _ _ _ _ L _ q2
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ ((fun i =>
         Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
         (HFin q18) _ (fun i => Fin (Nat.cast 2 ^ q2 i) :) (@Transfer.Prog.models_empty q1) q20 :); have q54 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q22 (@Transfer.tr_std q1 Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q4 i × Bool) q21 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :);
         have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Trail q18 J) _ (fun i => Fin (Nat.cast 2 ^ q2 i) → q4 i × Bool :) (@Transfer.Prog.models_empty q1) q26 :); have q52 := (fun (q7 : ShelfModel.Sample → Type)
         (q8 : Rep q1 A q7) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ q7 q27 q8 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ (W q18 J A) _ (fun i => (Fin (Nat.cast 2 ^ q2 i) → q4 i × Bool) × q7 i :) q15 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ (Ticket q18 J A) _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 i) → q4 i × Bool) × q7 i :) q11 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q50 := (fun (q34 : Reidx q1)
         (q35 : ((i : ShelfModel.Sample) → Fin (q2 (q34.run i)) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q34.run i)) → q4 (q34.run i) × Bool) × q7 (q34.run i) :)) (q36 : Rep q34.stage x q35) => have q39 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q2 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q3 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q34.run i)) q39
         (Rep.reidx q5 q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q7 (q34.run i)) q40 (Rep.reidx q8 q34) :); have q42 := (Transfer.Prog.models_push _ ((fun ρ => Fin ρ.1.1.2 → (Bool × Bool) × (Fin
         (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type → Type)) :) (SplitDeck L J A) _ x _ q35 q41 q36 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
         (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q3 q34)) :);
         have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ ((fun i => Nat.cast 2 ^ q2 (q34.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q34.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q45 :); have q48 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q34.stage t q37) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q37 q42 q38 :); have q47 := (Transfer.Prog.fits _
         ((fun ρ => Fin (2 ^ ρ.1.1.1.1.2) : ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2)) × ℕ → Type :)) :) (fun ρ => Std.pivot (fun i =>
         (ρ.1.2 i).1.1) ρ.2) _ (HFin q18) _ q43 q46 :); (Transfer.doneBase q34.stage _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℕ) q48 :) :); (Transfer.discharge _ _ (SplitDeck L J A) _ _ q33 q50 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
       exact Transfer.doneClose _ _ q58))

variable (p : Net I J)

/-- Bisect the first 2^L walk positions. At each step use gate permutations
at the split to drive gossip; retain side indicated by ticket. Thus
every permutation preserves vertex at final retained position (`keep`). -/
def drive (L : ℕˢ) :
    Driver L (Seed ((2:ℕˢ)^L) I J A) (Ticket ((2:ℕˢ)^L) J A) :=
  @Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2) ≃ (delta% ρ.2))) (fun
    (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2) ≃ (delta% ρ.2))) => ℕ → (Fin (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (Bool × Bool) × (Fin
    (Nat.cast (nat_lit 2) ^ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool) × (delta% (delta% (delta% ρ.1).1).2)) → Std.Ticket (Nat.cast
    (nat_lit 2) ^ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) → Equiv.Perm (Std.Seed (Nat.cast
    (nat_lit 2) ^ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ t x => Std.gate (delta% ρ.2) (Std.pivot (fun i =>
    (delta% (delta% (x i).1).1)) t)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Type) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2) ≃ (delta% ρ.2)) (Net I J) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty L) J) A) I) p) (@Driver L (@Seed (@HPow.hPow (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _
    (@OfNat.ofNat (NSA.Obj.El (fixed ℕ)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℕ)) (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 0))))) L) I J A) (@Ticket (@HPow.hPow (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℕ)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℕ)) (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))) L) J A)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q34 : (NSA.Obj.El (fixed ℕ)) := 2 ^ L
       let q45 := Ticket q34 J A
       let q49 := Seed q34 I J A
       let q56 := Net q49 q45
       have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q67 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ I _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q7 q10 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q66 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage p q14) =>
         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type ℕ) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q28
         (@Transfer.tr_std q13.stage Type Bool) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool)
         (@Transfer.Prog.models_empty q13.stage) q30 :); have q64 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13.stage L q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q16
         (@Transfer.Prog.models_empty q13.stage) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run i)) q20 (Rep.reidx q3 q13) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin L) _ (fun i => Fin (q16 i)) (@Transfer.Prog.models_empty q13.stage) q26 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
         (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ q16 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ ℕ _)) q17) :);
         have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ ((fun i => Nat.cast 2 ^ q16 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q13.stage) q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q34) _ (fun i => Fin (Nat.cast 2 ^ q16 i) :) (@Transfer.Prog.models_empty q13.stage) q36 :); have q38 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ (Hop J) _ (fun i => q2 (q13.run i) × Bool) q37 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
         (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13)) (@Transfer.tr_std q13.stage Type Bool))) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ (Trail q34 J) _ (fun i => Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool :) (@Transfer.Prog.models_empty q13.stage) q39 :); have q62 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q13.stage A q18) =>
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q18 q21 q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run i)) q22 (Rep.reidx q6 q13) :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2 ≃ ρ.2) (Net I J) _ p _ q14 q23 q15 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q18 q40 q19 :); have q42 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (W q34 J A) _ (fun i => (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i :) q31 q42 :);
         have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q16 i) → q2
         (q13.run i) × Bool) × q18 i :) q27 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Deck L q45) _ (fun i => Fin
         (q16 i) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i :) (@Transfer.Prog.models_empty q13.stage) q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => q5
         (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i :) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13)) q42)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2
         (q13.run i) × Bool) × q18 i :) q50 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q13.stage)
         (Rep.reidx q6 q13)) q42)) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q16 i) → q2
         (q13.run i) × Bool) × q18 i :) (@Transfer.Prog.models_empty q13.stage) q44 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q49) _ (fun i => q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2
         (q13.run i) × Bool) × q18 i ≃ q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i :) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :);
         have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i → q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2
         (q13.run i) × Bool) × q18 i ≃ q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i :) q48 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
         have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (Deck L q45) q56) _ (fun i => (Fin (q16 i) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i) → (Bool × Bool) × (Fin
         (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i → q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i ≃ q5 (q13.run i) × (Fin (Nat.cast 2 ^ q16 i) → q2 (q13.run i) × Bool) × q18 i :) q25 q58 :);
         have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.fits _ ((fun ρ => ℕ → (Fin ρ.1.1.1.1.2 → (Bool × Bool) × (Fin
         (Nat.cast 2 ^ ρ.1.1.1.1.2) → ρ.1.1.1.2 × Bool) × ρ.1.1.2) → Std.Ticket (Nat.cast 2 ^ ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 → Equiv.Perm (Std.Seed
         (Nat.cast 2 ^ ρ.1.1.1.1.2) ρ.1.2 ρ.1.1.1.2 ρ.1.1.2) : ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2 ≃ ρ.2) → Type)) :) (fun ρ t x => Std.gate ρ.2 (Std.pivot (fun i => (x i).1.1) t)) _
         (Driver L q49 q45) _ q24 q60 :); (Transfer.doneBase q13.stage _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q13.stage Type ℕ) q64 :) :); (Transfer.discharge _ _ (Net I J) _ _ q12 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
       exact Transfer.doneClose _ _ q71))

theorem drive_eq {L : ℕˢ} (t : ℕˢ) (x : SplitDeck L J A) :
    drive p L t x = gate p (pivot x t) := by (suffices q0 : ∀ {L : ℕ} {J A I : Type} (p : J → I ≃ I) (t : ℕ) (x : Fin L → (Bool × Bool) × (Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) L) → J × Bool) × A), Eq (α := (Bool × Bool) × (Fin
                                                (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) L) → J × Bool) × A → I × (Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) L) → J × Bool) × A ≃ I × (Fin (HPow.hPow (α := ℕ) (Nat.cast
                                                (nat_lit 2)) L) → J × Bool) × A) ((fun (t : ℕ) (x : Fin L → (Bool × Bool) × (Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) L) → J × Bool) × A) => (Std.gate p (Std.pivot (fun (i : Fin L) =>
                                                (x i).1.1) t) : Std.Ticket (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) L) J A → Equiv.Perm (Std.Seed (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) L) I J A))) t x) (Std.gate p (Std.pivot (fun
                                                (i : Fin L) => (x i).1.1) t)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q6 := GermKit.U.standard Type
                                                 let q28 := ProdObj Bit Bit
                                                 have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q32 : (NSA.Obj.El (fixed ℕ)) := 2 ^ L
                                                 let q35 := HFin q32
                                                 let q42 := Trail q32 J
                                                 let q46 := W q32 J A
                                                 let q49 := Ticket q32 J A
                                                 let q55 := Deck L q49
                                                 let q56 := Seed q32 I J A
                                                 let q57 := Net q56 q49
                                                 let q58 := Arr q55 q57
                                                 let q59 : (NSA.Obj.El (Driver L q56 q49)) := drive p L
                                                 have q159 := fun (q92 : ShelfModel.Stage) => have q157 := (fun (q93 : ShelfModel.Sample → Type) (q94 : Rep q92 J q93) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q93
                                                   (@Transfer.Prog.models_empty q92) q94 :); have q155 := (fun (q95 : ShelfModel.Sample → Type) (q96 : Rep q92 I q95) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q95
                                                   (@Transfer.Prog.models_empty q92) q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q95 q98 q96 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 ≃ ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q95 i ≃ q95 i) q97 q100 :); have q102 := (Transfer.Prog.rep_readType _
                                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q154 := (fun (q103 : Reidx q92) (q104 : (i : ShelfModel.Sample) → q93 (q103.run i) → q95 (q103.run i) ≃ q95 (q103.run i))
                                                   (q105 : Rep q103.stage p q104) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q103.stage)
                                                   (@Transfer.tr_std q103.stage Type ℕ) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q103.stage)
                                                   (@Transfer.tr_std q103.stage Type Bool) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q118 (@Transfer.tr_std q103.stage Type Bool) :);
                                                   have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q28 _ (fun i => Bool × Bool)
                                                   (@Transfer.Prog.models_empty q103.stage) q120 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q95 (q103.run i)) (@Transfer.Prog.models_empty q103.stage)
                                                   (Rep.reidx q96 q103) :); have q152 := (fun (q106 : ShelfModel.Sample → ℕ) (q107 : Rep q103.stage L q106) => have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q106
                                                   (@Transfer.Prog.models_empty q103.stage) q107 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q93 (q103.run i)) q110 (Rep.reidx q94 q103) :);
                                                   have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin L) _ (fun i => Fin (q106 i))
                                                   (@Transfer.Prog.models_empty q103.stage) q116 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ q106
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q103.stage) (@Transfer.tr_std _ ℕ _)) q107) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ q32 _ ((fun i => Nat.cast 2 ^ q106 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q103.stage) q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   Fin ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => Fin (Nat.cast 2 ^ q106 i) :) (@Transfer.Prog.models_empty q103.stage) q124 :);
                                                   have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q93 (q103.run i) × Bool) q125 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                   (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ J _ _ (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q94 q103))
                                                   (@Transfer.tr_std q103.stage Type Bool))) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q6 _ q42 _ (fun i => Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool :) (@Transfer.Prog.models_empty q103.stage) q127 :); have q150 := (fun (q108 : ShelfModel.Sample → Type)
                                                   (q109 : Rep q103.stage A q108) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ q108 q111 q109 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _
                                                   (fun i => q95 (q103.run i)) q112 (Rep.reidx q96 q103) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2 ≃ ρ.2) (Net I J) _ p _ q104 q113 q105 :);
                                                   have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ q108 q128 q109 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q129 :);
                                                   have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) q121 q130 :);
                                                   have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => (Bool × Bool) × (Fin
                                                   (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) q117 q132 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q133 :);
                                                   have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q55 _ (fun i => Fin (q106 i) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :)
                                                   (@Transfer.Prog.models_empty q103.stage) q134 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (Nat.cast 2 ^ q106 i) → q93
                                                   (q103.run i) × Bool) × q108 i :) q136 q130 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q6 _ q56 _ (fun i => q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) (@Transfer.Prog.models_empty q103.stage) q138 :);
                                                   have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q56 _ (fun i => q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) q139 q138 :);
                                                   have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => (Bool × Bool) × (Fin
                                                   (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) (@Transfer.Prog.models_empty q103.stage) q132 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm q56) _
                                                   (fun i => q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i ≃ q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93
                                                   (q103.run i) × Bool) × q108 i :) q142 q141 :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q6 _ q57 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i → q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93
                                                   (q103.run i) × Bool) × q108 i ≃ q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) q135 q144 :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 → ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q58 _ (fun i => (Fin (q106 i) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q106 i) → q93
                                                   (q103.run i) × Bool) × q108 i) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i → q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93
                                                   (q103.run i) × Bool) × q108 i ≃ q95 (q103.run i) × (Fin (Nat.cast 2 ^ q106 i) → q93 (q103.run i) × Bool) × q108 i :) q115 q146 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 → ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.fits _ ((fun ρ => ℕ → (Fin ρ.1.1.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.1.1.2) → ρ.1.1.1.2 × Bool) × ρ.1.1.2) → Std.Ticket
                                                   (Nat.cast 2 ^ ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 → Equiv.Perm (Std.Seed
                                                   (Nat.cast 2 ^ ρ.1.1.1.1.2) ρ.1.2 ρ.1.1.1.2 ρ.1.1.2) : ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2 ≃ ρ.2) → Type)) :) (fun ρ t x => Std.gate ρ.2
                                                   (Std.pivot (fun i => (x i).1.1) t)) _ (Driver L q56 q49) _ q114 q148 :); (Transfer.doneBase q103.stage _ q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103.stage
                                                   (Type 1) Type) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103.stage Type ℕ) q152 :) :); (Transfer.discharge _ _ (Net I J) _ _ q102 q154 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) Type) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) Type) q157 :)
                                                 have q232 := fun (q178 : ShelfModel.Stage) => have q188 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q178)
                                                   (@Transfer.tr_std q178 Type Bool) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q188 (@Transfer.tr_std q178 Type Bool) :);
                                                   have q190 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q28 _ (fun i => Bool × Bool)
                                                   (@Transfer.Prog.models_empty q178) q190 :); have q230 := (fun (q179 : ShelfModel.Sample → ℕ) (q180 : Rep q178 L q179) => have q185 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ L _ q179 (@Transfer.Prog.models_empty q178) q180 :); have q186 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q185 :); have q187 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q6 _ (HFin L) _ (fun i => Fin (q179 i)) (@Transfer.Prog.models_empty q178) q186 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _
                                                   (@Transfer.Prog.models_push q178 _ _ _ _ L _ q179 (@Transfer.Prog.models_push q178 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q178) (@Transfer.tr_std q178 ℕ _)) q180) :);
                                                   have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ ((fun i => Nat.cast 2 ^ q179 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q178) q192 :);
                                                   have q194 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => Fin (Nat.cast 2 ^ q179 i) :)
                                                   (@Transfer.Prog.models_empty q178) q194 :); have q228 := (fun (q181 : ShelfModel.Sample → Type) (q182 : Rep q178 J q181) => have q196 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type) q6 _ J _ q181 (@Transfer.Prog.models_empty q178) q182 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q196
                                                   (@Transfer.tr_std q178 Type Bool) :); have q198 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _
                                                   (fun i => q181 i × Bool) q195 q198 :); have q200 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _
                                                   (fun i => Fin (Nat.cast 2 ^ q179 i) → q181 i × Bool :) (@Transfer.Prog.models_empty q178) q200 :); have q226 := (fun (q183 : ShelfModel.Sample → Type) (q184 : Rep q178 A q183) =>
                                                   have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ q183 q201 q184 :); have q203 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q202 :);
                                                   have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (Nat.cast 2 ^ q179 i) → q181 i × Bool) × q183 i :) q191 q203 :);
                                                   have q205 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => (Bool × Bool) × (Fin
                                                   (Nat.cast 2 ^ q179 i) → q181 i × Bool) × q183 i :) q187 q205 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q206 :); have q224 := (fun (q208 : Reidx q178)
                                                   (q209 : ((i : ShelfModel.Sample) → Fin (q179 (q208.run i)) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q179 (q208.run i)) → q181 (q208.run i) × Bool) × q183 (q208.run i) :))
                                                   (q210 : Rep q208.stage x q209) => have q213 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q179 (q208.run i)) (@Transfer.Prog.models_empty q208.stage)
                                                   (Rep.reidx q180 q208) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q181 (q208.run i)) q213 (Rep.reidx q182 q208) :);
                                                   have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q183 (q208.run i)) q214 (Rep.reidx q184 q208) :); have q216 := (Transfer.Prog.models_push _ ((fun ρ =>
                                                   Fin ρ.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type → Type)) :) (SplitDeck L J A) _ x _ q209 q215 q210 :);
                                                   have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                   (@Transfer.Prog.models_empty q208.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q180 q208)) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ ((fun i =>
                                                   Nat.cast 2 ^ q179 (q208.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q208.stage) q218 :); have q220 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q219 :);
                                                   have q222 := (fun (q211 : ShelfModel.Sample → ℕ) (q212 : Rep q208.stage t q211) => have q217 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q211 q216 q212 :);
                                                   have q221 := (Transfer.Prog.fits _ ((fun ρ => Fin (2 ^ ρ.1.1.1.1.2) : ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → (Bool × Bool) × (Fin
                                                   (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2)) × ℕ → Type :)) :) (fun ρ => Std.pivot (fun i => (ρ.1.2 i).1.1) ρ.2) _ q35 _ q217 q220 :); (Transfer.doneBase q208.stage _ q221 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q208.stage Type ℕ) q222 :) :); (Transfer.discharge _ _ (SplitDeck L J A) _ _ q207 q224 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                   (@Transfer.tr_std q178 (Type 1) Type) q226 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q178 (Type 1) Type) q228 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q178 Type ℕ) q230 :)
                                                 have q255 := fun (q1 : ShelfModel.Stage) => have q253 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 L q2) => have q251 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) =>
                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q249 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 A q7) =>
                                                   have q247 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q1 I q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q9 (@Transfer.Prog.models_empty q1) q10 :);
                                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :);
                                                   have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q9 i ≃ q9 i) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                                   have q246 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q4 (q17.run i) → q9 (q17.run i) ≃ q9 (q17.run i)) (q19 : Rep q17.stage p q18) => have q22 := (Transfer.Prog.models_push _
                                                   (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin L) _ (fun i => Fin (q2 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q23 :);
                                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :);
                                                   have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q25 (@Transfer.tr_std q17.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q28 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q17.stage) q27 :);
                                                   have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                   (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q3 q17)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ ((fun i => Nat.cast 2 ^ q2
                                                   (q17.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q17.stage) q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :);
                                                   have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => Fin (Nat.cast 2 ^ q2 (q17.run i)) :) (@Transfer.Prog.models_empty q17.stage) q34 :);
                                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q5 q17) :);
                                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q37 (@Transfer.tr_std q17.stage Type Bool) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Hop J) _ (fun i => q4 (q17.run i) × Bool) q36 q39 :); have q41 := (Transfer.Prog.rep_readType _
                                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => Fin (Nat.cast 2 ^ q2 (q17.run i)) → q4 (q17.run i) × Bool :)
                                                   (@Transfer.Prog.models_empty q17.stage) q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q7 (q17.run i)) q43 (Rep.reidx q8 q17) :);
                                                   have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (Nat.cast 2 ^ q2
                                                   (q17.run i)) → q4 (q17.run i) × Bool) × q7 (q17.run i) :) q29 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q47 :); have q50 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q6 _ q49 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run i)) → q4 (q17.run i) × Bool) × q7 (q17.run i) :) q24 q48 :); have q51 := (Transfer.Prog.rep_readType _
                                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q244 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q17.stage t q20) => have q242 := (fun (q52 : Reidx q17.stage)
                                                   (q53 : ((i : ShelfModel.Sample) → Fin (q2 (q17.run (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run
                                                   (q52.run i)) :)) (q54 : Rep q52.stage x q53) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin L) _ (fun i => Fin (q2 (q17.run (q52.run i))))
                                                   (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ L _ _ (@Transfer.Prog.models_empty q52.stage)
                                                   (@Rep.reidx _ _ _ L _ (Rep.reidx q3 q17) q52))) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q52.stage)
                                                   (@Transfer.tr_std q52.stage Type Bool) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q61 (@Transfer.tr_std q52.stage Type Bool) :);
                                                   have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q28 _ (fun i => Bool × Bool)
                                                   (@Transfer.Prog.models_empty q52.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ L _ (Rep.reidx q3 q17) q52)) :);
                                                   have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ ((fun i => Nat.cast 2 ^ q2 (q17.run (q52.run i)) : (ShelfModel.Sample → ℕ)) :)
                                                   (@Transfer.Prog.models_empty q52.stage) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _
                                                   (fun i => Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) :) (@Transfer.Prog.models_empty q52.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4
                                                   (q17.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q5 q17) q52) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q69
                                                   (@Transfer.tr_std q52.stage Type Bool) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                   (Hop J) _ (fun i => q4 (q17.run (q52.run i)) × Bool) q68 q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q6 _ q42 _ (fun i => Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool :) (@Transfer.Prog.models_empty q52.stage) q73 :);
                                                   have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q7 (q17.run (q52.run i))) q74 (Rep.reidx (Rep.reidx q8 q17) q52) :); have q76 := (Transfer.Prog.rep_readType _
                                                   (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run
                                                   (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) :) q64 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q6 _ q49 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) :) q60 q78 :);
                                                   have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q55 _ (fun i => Fin (q2 (q17.run
                                                   (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) :) (@Transfer.Prog.models_empty q52.stage) q80 :);
                                                   have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q9 (q17.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q10 q17) q52) :);
                                                   have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run
                                                   (q52.run i)) :) q82 q76 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q56 _ (fun i => q9
                                                   (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) :) (@Transfer.Prog.models_empty q52.stage) q84 :);
                                                   have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q56 _ (fun i => q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7
                                                   (q17.run (q52.run i)) :) q85 q84 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _
                                                   (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) :) (@Transfer.Prog.models_empty q52.stage) q78 :);
                                                   have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm q56) _ (fun i => q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run
                                                   (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) ≃ q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run
                                                   (q52.run i)) :) q88 q87 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q57 _ (fun i =>
                                                   (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) → q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run
                                                   (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) ≃ q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7
                                                   (q17.run (q52.run i)) :) q81 q90 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q2 (q17.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage)
                                                   (Rep.reidx (Rep.reidx q3 q17) q52) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q17.run (q52.run i))) q160 (Rep.reidx (Rep.reidx q5 q17) q52) :);
                                                   have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q7 (q17.run (q52.run i))) q161 (Rep.reidx (Rep.reidx q8 q17) q52) :); have q163 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q6 _ I _ (fun i => q9 (q17.run (q52.run i))) q162 (Rep.reidx (Rep.reidx q10 q17) q52) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2 ≃ ρ.2)
                                                   (Net I J) _ p _ (fun i => q18 (q52.run i)) q163 (@Rep.reidx _ _ _ p q18 q19 q52) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q164 :);
                                                   have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std q52.stage Type ℕ) :);
                                                   have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q58 _ (fun i => (Fin (q2 (q17.run (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run
                                                   (q52.run i)) × Bool) × q7 (q17.run (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) → q9 (q17.run
                                                   (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) ≃ q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run
                                                   (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) :) q166 (@Transfer.Prog.rep_readType _ _ _ _ _ q91) :); have q168 := (@Transfer.Prog.models_push q52.stage
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q58) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                   Type) q6 Transfer.Prog.empty (fixed ℕ)) q58) q59 ((fun i => ⟨⟨PUnit.unit, ℕ⟩, (Fin (q2 (q17.run (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run
                                                   (q52.run i)) × Bool) × q7 (q17.run (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) → q9 (q17.run
                                                   (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) ≃ q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run
                                                   (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i t x => Std.gate (q18 (q52.run i))
                                                   (Std.pivot (fun i_1 => (x i_1).1.1) t)) q167 q165 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ t _ (fun i => q20 (q52.run i)) q168 (Rep.reidx q21 q52) :);
                                                   have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q58 q59 t) _ q169 :); have q171 := (@Transfer.Prog.models_push q52.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                   (fun ρ => ρ.1.2 → ρ.2) q58 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q55) q57) (ieval q59 t)
                                                   ((fun i => ⟨⟨PUnit.unit, Fin (q2 (q17.run (q52.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run
                                                   (q52.run i))⟩, (Bool × Bool) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) → q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2
                                                   (q17.run (q52.run i))) → q4 (q17.run (q52.run i)) × Bool) × q7 (q17.run (q52.run i)) ≃ q9 (q17.run (q52.run i)) × (Fin (Nat.cast 2 ^ q2 (q17.run (q52.run i))) → q4 (q17.run
                                                   (q52.run i)) × Bool) × q7 (q17.run (q52.run i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i x => Std.gate (q18 (q52.run i)) (Std.pivot (fun i_1 => (x i_1).1.1)
                                                   (q20 (q52.run i)))) q91 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q55 _ x _ q53 q171 q54 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@ieval._proof_1 q55 q57 (ieval q59 t) x) _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q17.run (q52.run i))) q82 (Rep.reidx
                                                   (Rep.reidx q5 q17) q52) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ A _ (fun i => q7 (q17.run (q52.run i))) q174 (Rep.reidx (Rep.reidx q8 q17) q52) :);
                                                   have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ ((fun i => Nat.cast 2 ^ q2 (q17.run (q52.run i)) : (ShelfModel.Sample → ℕ)) :) q175 q65 :);
                                                   have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ p _ (fun i => q18 (q52.run i)) q176 (Rep.reidx q19 q52) :);
                                                   have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q232) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q53 q162 q54)
                                                   (Rep.reidx q21 q52)) :); have q234 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ =>
                                                   Fin ρ.1.2) q35 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ℕ) (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push
                                                   ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 (Transfer.Prog.push
                                                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) J) A) q32) p) (pivot x t) ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run
                                                   (q52.run i))⟩, q4 (q17.run (q52.run i))⟩, q7 (q17.run (q52.run i))⟩, Nat.cast 2 ^ q2 (q17.run (q52.run i))⟩, q18
                                                   (q52.run i)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2))) :) (fun i => Std.pivot (fun i_1 =>
                                                   (q53 i i_1).1.1) (q20 (q52.run i))) q177 q233 :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 I J A q32 p (pivot x t)) _ q234 :); have q236 := (Transfer.tr_eq _ _ (ieval
                                                   (ieval q59 t) x) (gate p (pivot x t)) _ _ q173 q235 :); have q240 : (∀ (q237 : ShelfModel.Sample), Eq (α := (Bool × Bool) × (Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2 (q17.run
                                                                                                             (q52.run q237)))) → q4 (q17.run (q52.run q237)) × Bool) × q7 (q17.run (q52.run q237)) → q9 (q17.run (q52.run q237)) × (Fin
                                                                                                             (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2 (q17.run (q52.run q237)))) → q4 (q17.run (q52.run q237)) × Bool) × q7 (q17.run
                                                                                                             (q52.run q237)) ≃ q9 (q17.run (q52.run q237)) × (Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2 (q17.run (q52.run q237)))) → q4
                                                                                                             (q17.run (q52.run q237)) × Bool) × q7 (q17.run (q52.run q237))) ((fun (t : ℕ) (x : Fin (q2 (q17.run
                                                                                                             (q52.run q237))) → (Bool × Bool) × (Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2 (q17.run (q52.run q237)))) → q4 (q17.run
                                                                                                             (q52.run q237)) × Bool) × q7 (q17.run (q52.run q237))) => (Std.gate (q18 (q52.run q237)) (Std.pivot (fun (i : Fin (q2 (q17.run
                                                                                                             (q52.run q237)))) => (x i).1.1) t) : Std.Ticket (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2 (q17.run (q52.run q237)))) (q4
                                                                                                             (q17.run (q52.run q237))) (q7 (q17.run (q52.run q237))) → Equiv.Perm (Std.Seed (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2
                                                                                                             (q17.run (q52.run q237)))) (q9 (q17.run (q52.run q237))) (q4 (q17.run (q52.run q237))) (q7 (q17.run (q52.run q237)))))) (q20
                                                                                                             (q52.run q237)) (q53 q237)) (Std.gate (q18 (q52.run q237)) (Std.pivot (fun (i : Fin (q2 (q17.run (q52.run q237)))) =>
                                                                                                             (q53 q237 i).1.1) (q20 (q52.run q237))))) := (fun (q237 : ShelfModel.Sample) => let q238 := (q17.run (q52.run q237) :); (@q0
                                                   (q2 q238) (q4 q238) (q7 q238) (q9 q238) (q18 (q52.run q237)) (q20 (q52.run q237)) (q53 q237) :) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q236 q240) :) :);
                                                   (Transfer.discharge _ _ (SplitDeck L J A) _ _ q51 q242 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q244 :) :); (Transfer.discharge _ _
                                                   (Net I J) _ _ q16 q246 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                   (Type 1) Type) q249 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q251 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q253 :)
                                                 exact Transfer.doneClose _ _ q255); clear I J A p drive_eq L t x; intro L J A I p t x); rfl

open Deck

theorem keep {L : ℕˢ} (j : Ticket ((2:ℕˢ)^L) J A) (t : ℕˢ) (l : t < L)
    (x : SplitDeck L J A) (z : Seed ((2:ℕˢ)^L) I J A) :
    vertex p (hval (hit x)) (drive p L t (cap j x t) (get j x t) z) =
      vertex p (hval (hit x)) z := by
  rw [drive_eq]
  apply fixed_vertex
  · generalize hit x = i; (suffices q0 : ∀ {L : ℕ} (i : Fin (Nat.cast (nat_lit 2) ^ L)), i.val ≤ Nat.cast (nat_lit 2) ^ L from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q6 : (NSA.Obj.El (fixed ℕ)) := 2 ^ L
                              have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 L q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _
                                (@Transfer.Prog.models_push q1 _ _ _ _ L _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q6 _ ((fun i => Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
                                have q22 := (fun (q9 : Reidx q1) (q10 : ((i : ShelfModel.Sample) → Fin (Nat.cast 2 ^ q2 (q9.run i)) :)) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _))
                                (@Rep.reidx q1 _ _ L q2 q3 q9)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ ((fun i => Nat.cast 2 ^ q2 (q9.run i) : (ShelfModel.Sample → ℕ)) :)
                                (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q6) _ i _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@hval._proof_1 q6 i) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q10 i).val) (@Transfer.Prog.models_empty q9.stage) q15 :);
                                have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ ((fun i => Nat.cast 2 ^ q2 (q9.run i) : (ShelfModel.Sample → ℕ)) :) q16 q12 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => @q0 (q2 (q9.run q19)) (q10 q19) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.discharge _ _
                                (HFin q6) _ _ q8 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                              exact Transfer.doneClose _ _ q25); clear L j l x z i; intro L i); exact i.isLt.le
  · (suffices q0 : ∀ (t : ℕ) {L : ℕ}, t < L → ∀ {J A : Type} (x : Fin L → (Bool × Bool) × (Fin (Nat.cast (nat_lit 2) ^ L) → J × Bool) × A) (j : (Bool × Bool) × (Fin (Nat.cast (nat_lit 2) ^ L) → J × Bool) × A), (if h : t < L then x
       ⟨t, h⟩ else j).1.1 = true ↔ (Std.pivot (fun (i : Fin L) => ((fun (i : Fin L) => if i.val < t then x i else j) i).1.1) t).val < (Std.target fun (i : Fin L) => (x i).1.1).val from (by
        set_option backward.isDefEq.respectTransparency false in
        let q13 := GermKit.U.standard Type
        let q22 := ProdObj Bit Bit
        have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q26 : (NSA.Obj.El (fixed ℕ)) := 2 ^ L
        let q29 := HFin q26
        let q36 := Trail q26 J
        let q40 := W q26 J A
        let q43 := Ticket q26 J A
        let q49 := SplitDeck L J A
        let q71 := Deck.get j x t
        let q100 := pivot (cap j x t) t
        have q154 := fun (q101 : ShelfModel.Stage) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q101) (@Transfer.tr_std q101 Type Bool) :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q111 (@Transfer.tr_std q101 Type Bool) :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q101) q113 :); have q152 := (fun (q102 : ShelfModel.Sample → ℕ) (q103 : Rep q101 L q102) =>
          have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q102 (@Transfer.Prog.models_empty q101) q103 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin L) _ (fun i => Fin (q102 i)) (@Transfer.Prog.models_empty q101) q109 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push q101 _ _ _ _ L _ q102 (@Transfer.Prog.models_push q101 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q101) (@Transfer.tr_std q101 ℕ _)) q103) :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i => Nat.cast 2 ^ q102 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q101) q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (Nat.cast 2 ^ q102 i) :) (@Transfer.Prog.models_empty q101) q117 :); have q150 := (fun (q104 : ShelfModel.Sample → Type)
          (q105 : Rep q101 J q104) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q104 (@Transfer.Prog.models_empty q101) q105 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i =>
          Bool) q119 (@Transfer.tr_std q101 Type Bool) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Hop J) _ (fun i =>
          q104 i × Bool) q118 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q36 _ (fun i => Fin
          (Nat.cast 2 ^ q102 i) → q104 i × Bool :) (@Transfer.Prog.models_empty q101) q123 :); have q148 := (fun (q106 : ShelfModel.Sample → Type) (q107 : Rep q101 A q106) => have q125 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ A _ q106 q124 q107 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q40 _ (fun i => (Fin
          (Nat.cast 2 ^ q102 i) → q104 i × Bool) × q106 i :) q114 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q43 _ (fun i =>
          (Bool × Bool) × (Fin (Nat.cast 2 ^ q102 i) → q104 i × Bool) × q106 i :) q110 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q129 :); have q147 := (fun (q131 : Reidx q101)
          (q132 : ((i : ShelfModel.Sample) → Fin (q102 (q131.run i)) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q102 (q131.run i)) → q104 (q131.run i) × Bool) × q106 (q131.run i) :)) (q133 : Rep q131.stage (cap j x t) q132) =>
          have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q102 (q131.run i)) (@Transfer.Prog.models_empty q131.stage) (Rep.reidx q103 q131) :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ J _ (fun i => q104 (q131.run i)) q136 (Rep.reidx q105 q131) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ A _ (fun i => q106 (q131.run i)) q137 (Rep.reidx q107 q131) :);
          have q139 := (Transfer.Prog.models_push _ ((fun ρ => Fin ρ.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type → Type)) :) q49 _
          (cap j x t) _ q132 q138 q133 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q131.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q103 q131)) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i => Nat.cast 2 ^ q102
          (q131.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q131.stage) q141 :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q142 :); have q145 := (fun (q134 : ShelfModel.Sample → ℕ)
          (q135 : Rep q131.stage t q134) => have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q134 q139 q135 :); have q144 := (Transfer.Prog.fits _ ((fun ρ => Fin
          (2 ^ ρ.1.1.1.1.2) : ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2)) × ℕ → Type :)) :) (fun ρ => Std.pivot (fun i =>
          (ρ.1.2 i).1.1) ρ.2) _ q29 _ q140 q143 :); (Transfer.doneBase q131.stage _ q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131.stage Type ℕ) q145 :) :); (Transfer.discharge _ _ q49 _ _ q130 q147 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type 1) Type) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type 1) Type) q150 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type ℕ) q152 :)
        have q217 := fun (q169 : ShelfModel.Stage) => have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q169) (@Transfer.tr_std q169 Type Bool) :);
          have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q179 (@Transfer.tr_std q169 Type Bool) :); have q181 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q180 :);
          have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q169) q181 :); have q215 := (fun (q170 : ShelfModel.Sample → ℕ) (q171 : Rep q169 L q170) =>
          have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q170 (@Transfer.Prog.models_empty q169) q171 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q176 :);
          have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin L) _ (fun i => Fin (q170 i)) (@Transfer.Prog.models_empty q169) q177 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push q169 _ _ _ _ L _ q170 (@Transfer.Prog.models_push q169 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q169) (@Transfer.tr_std q169 ℕ _)) q171) :);
          have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i => Nat.cast 2 ^ q170 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q169) q183 :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (Nat.cast 2 ^ q170 i) :) (@Transfer.Prog.models_empty q169) q185 :); have q213 := (fun (q172 : ShelfModel.Sample → Type)
          (q173 : Rep q169 J q172) => have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q172 (@Transfer.Prog.models_empty q169) q173 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i =>
          Bool) q187 (@Transfer.tr_std q169 Type Bool) :); have q189 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Hop J) _ (fun i =>
          q172 i × Bool) q186 q189 :); have q191 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q36 _ (fun i => Fin
          (Nat.cast 2 ^ q170 i) → q172 i × Bool :) (@Transfer.Prog.models_empty q169) q191 :); have q211 := (fun (q174 : ShelfModel.Sample → Type) (q175 : Rep q169 A q174) => have q193 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ A _ q174 q192 q175 :); have q194 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q40 _ (fun i => (Fin
          (Nat.cast 2 ^ q170 i) → q172 i × Bool) × q174 i :) q182 q194 :); have q196 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q43 _ (fun i =>
          (Bool × Bool) × (Fin (Nat.cast 2 ^ q170 i) → q172 i × Bool) × q174 i :) q178 q196 :); have q198 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q197 :); have q210 := (fun (q199 : Reidx q169)
          (q200 : ((i : ShelfModel.Sample) → Fin (q170 (q199.run i)) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q170 (q199.run i)) → q172 (q199.run i) × Bool) × q174 (q199.run i) :)) (q201 : Rep q199.stage x q200) =>
          have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q170 (q199.run i)) (@Transfer.Prog.models_empty q199.stage) (Rep.reidx q171 q199) :); have q203 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ J _ (fun i => q172 (q199.run i)) q202 (Rep.reidx q173 q199) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ A _ (fun i => q174 (q199.run i)) q203 (Rep.reidx q175 q199) :);
          have q205 := (Transfer.Prog.models_push _ ((fun ρ => Fin ρ.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type → Type)) :) q49 _ x _ q200 q204 q201 :);
          have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q199.stage)
          (@Transfer.tr_std _ ℕ _)) (Rep.reidx q171 q199)) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i => Nat.cast 2 ^ q170 (q199.run i) : (ShelfModel.Sample → ℕ)) :)
          (@Transfer.Prog.models_empty q199.stage) q206 :); have q208 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q207 :); have q209 := (Transfer.Prog.fits _ ((fun ρ => Fin
          (2 ^ ρ.1.1.1.2) : ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → (Bool × Bool) × (Fin (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2) → Type :)) :) (fun ρ => Std.target fun i =>
          (ρ.2 i).1.1) _ q29 _ q205 q208 :); (Transfer.doneBase q199.stage _ q209 :) :); (Transfer.discharge _ _ q49 _ _ q198 q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q169 (Type 1) Type) q211 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q169 (Type 1) Type) q213 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q169 Type ℕ) q215 :)
        have q238 := fun (q1 : ShelfModel.Stage) => have q236 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q234 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
          have q233 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q4 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin L) _ (fun i => Fin (q4
          (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q19 (@Transfer.tr_std q9.stage Type Bool) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q9.stage) q21 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _
          (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q5 q9)) :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i => Nat.cast 2 ^ q4 (q9.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (Nat.cast 2 ^ q4 (q9.run i)) :) (@Transfer.Prog.models_empty q9.stage) q28 :); have q231 := (fun (q11 : ShelfModel.Sample → Type)
          (q12 : Rep q9.stage J q11) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i =>
          Bool) q31 (@Transfer.tr_std q9.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Hop J) _ (fun i =>
          q11 i × Bool) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q36 _ (fun i => Fin (Nat.cast 2 ^ q4
          (q9.run i)) → q11 i × Bool :) (@Transfer.Prog.models_empty q9.stage) q35 :); have q229 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q9.stage A q14) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ A _ q14 q37 q15 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q40 _ (fun i => (Fin (Nat.cast 2 ^ q4
          (q9.run i)) → q11 i × Bool) × q14 i :) q23 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q43 _ (fun i => (Bool × Bool) × (Fin
          (Nat.cast 2 ^ q4 (q9.run i)) → q11 i × Bool) × q14 i :) q18 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q228 := (fun (q46 : Reidx q9.stage) (q47 : ((i : ShelfModel.Sample) → Fin (q4
          (q9.run (q46.run i))) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q4 (q9.run (q46.run i))) → q11 (q46.run i) × Bool) × q14 (q46.run i) :)) (q48 : Rep q46.stage x q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type Bool) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q50
          (@Transfer.tr_std q46.stage Type Bool) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool × Bool)
          (@Transfer.Prog.models_empty q46.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ L _ (Rep.reidx q5 q9) q46)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i =>
          Nat.cast 2 ^ q4 (q9.run (q46.run i)) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q46.stage) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _
          (fun ρ => Type) q13 _ q29 _ (fun i => Fin (Nat.cast 2 ^ q4 (q9.run (q46.run i))) :) (@Transfer.Prog.models_empty q46.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q46.run i))
          (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q12 q46) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q58 (@Transfer.tr_std q46.stage Type Bool) :);
          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Hop J) _ (fun i => q11 (q46.run i) × Bool) q57 q60 :);
          have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q36 _ (fun i => Fin (Nat.cast 2 ^ q4 (q9.run (q46.run i))) → q11 (q46.run i) × Bool :)
          (@Transfer.Prog.models_empty q46.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ A _ (fun i => q14 (q46.run i)) q63 (Rep.reidx q15 q46) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q40 _ (fun i => (Fin (Nat.cast 2 ^ q4 (q9.run (q46.run i))) → q11 (q46.run i) × Bool) × q14 (q46.run i) :) q53 q65 :);
          have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q66 :); have q227 := (fun (q68 : Reidx q46.stage) (q69 : ((i : ShelfModel.Sample) → (Bool × Bool) × (Fin (Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))) → q11
          (q46.run (q68.run i)) × Bool) × q14 (q46.run (q68.run i)) :)) (q70 : Rep q68.stage j q69) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q68.stage)
          (@Transfer.tr_std q68.stage Type Bool) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q72 (@Transfer.tr_std q68.stage Type Bool) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool × Bool) (@Transfer.Prog.models_empty q68.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 L) _ (@Transfer.Prog.models_push _ _ _ _ _ L _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q68.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ L _
          (@Rep.reidx _ _ _ L _ (Rep.reidx q5 q9) q46) q68)) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ ((fun i => Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i))) : (ShelfModel.Sample → ℕ)) :)
          (@Transfer.Prog.models_empty q68.stage) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (Nat.cast 2 ^ q4 (q9.run
          (q46.run (q68.run i)))) :) (@Transfer.Prog.models_empty q68.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q46.run (q68.run i))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx
          (Rep.reidx q12 q46) q68) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q80 (@Transfer.tr_std q68.stage Type Bool) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Hop J) _ (fun i => q11 (q46.run (q68.run i)) × Bool) q79 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q36 _ (fun i => Fin (Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))) → q11 (q46.run (q68.run i)) × Bool :) (@Transfer.Prog.models_empty q68.stage) q84 :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ A _ (fun i => q14 (q46.run (q68.run i))) q85 (Rep.reidx (Rep.reidx q15 q46) q68) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q40 _ (fun i => (Fin (Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))) → q11 (q46.run (q68.run i)) × Bool) × q14 (q46.run (q68.run i)) :) q75 q87 :);
          have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q43 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))) → q11 (q46.run (q68.run i)) × Bool) × q14 (q46.run (q68.run i)) :)
          (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q88) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q46.run (q68.run i)))) q89 (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q46) q68) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q4 (q9.run (q46.run (q68.run i)))) q90 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q46) q68) :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) (Deck L q43) _ x _ (fun i => q47 (q68.run i)) q91 (@Rep.reidx _ q49 _ x q47 q48 q68) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.1.2) q43 _ j _ q69 q92 q70 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@get._proof_1 q43 L j x t) _ q93 :); have q95 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 × ρ.2) (ProdObj q22 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q22) q40) q71 ((fun i => ⟨⟨PUnit.unit, Bool × Bool⟩, (Fin
          (Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))) → q11 (q46.run (q68.run i)) × Bool) × q14 (q46.run (q68.run i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => if h : q2 (q9.run (q46.run
          (q68.run i))) < q4 (q9.run (q46.run (q68.run i))) then q47 (q68.run i) ⟨q2 (q9.run (q46.run (q68.run i))), h⟩ else q69 i) q88 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q22 q40 q71) _ q95 :);
          have q97 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q13 Transfer.Prog.empty Bit) Bit) (ifst q71) (fun i => ⟨⟨PUnit.unit, Bool⟩, Bool⟩) (fun i => (if h : q2 (q9.run (q46.run (q68.run i))) < q4 (q9.run (q46.run (q68.run i))) then q47 (q68.run i) ⟨q2 (q9.run (q46.run
          (q68.run i))), h⟩ else q69 i).1) q73 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Bit Bit (ifst q71)) _ q97 :); have q99 := (Transfer.tr_eq _ _ (ifst (ifst q71)) _ _ _ q98
          (@Transfer.tr_std q68.stage Bool true) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ L _ (fun i => q4 (q9.run (q46.run (q68.run i)))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q9) q46) q68) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q43 _ (fun i => (Bool × Bool) × (Fin (Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))) → q11 (q46.run (q68.run i)) × Bool) × q14
          (q46.run (q68.run i)) :) q155 (@Transfer.Prog.rep_readType _ _ _ _ _ q88) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q46.run (q68.run i)))) q156 (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q46) q68) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Deck L q43) _ x _ (fun i => q47 (q68.run i)) q157 (Rep.reidx q48 q68) :); have q159 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q43 _ j _ q69 q158 q70 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@cap._proof_1 q43 L j x t) _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q46.run
          (q68.run i))) q155 (Rep.reidx (Rep.reidx q12 q46) q68) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ A _ (fun i => q14 (q46.run (q68.run i))) q161 (Rep.reidx (Rep.reidx q15 q46) q68) :);
          have q163 := (@Transfer.Prog.models_push q68.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) ((fun ρ => Fin ρ.1.1.2 → (Bool × Bool) × (Fin
          (Nat.cast 2 ^ ρ.1.1.2) → ρ.1.2 × Bool) × ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type → Type)) :) q49 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
          (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty L) J) A) (cap j x t) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q46.run (q68.run i)))⟩, q11 (q46.run (q68.run i))⟩, q14 (q46.run (q68.run i))⟩)
          (fun i i_1 => if i_1.val < q2 (q9.run (q46.run (q68.run i))) then q47 (q68.run i) i_1 else q69 i) q162 q160 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q46.run
          (q68.run i)))) q163 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q46) q68) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q154) _ q164 :); have q166 := (@Transfer.Prog.models_push q68.stage
          ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q29 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q26) q100 ((fun i => ⟨PUnit.unit, Nat.cast 2 ^ q4 (q9.run (q46.run
          (q68.run i)))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => Std.pivot (fun i_1 => (if i_1.val < q2 (q9.run (q46.run (q68.run i))) then q47 (q68.run i) i_1 else q69 i).1.1) (q2 (q9.run (q46.run
          (q68.run i))))) q77 q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q26 q100) _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q100) _ (fun i => (Std.pivot (fun i_1 =>
          (if i_1.val < q2 (q9.run (q46.run (q68.run i))) then q47 (q68.run i) i_1 else q69 i).1.1) (q2 (q9.run (q46.run (q68.run i))))).val) (@Transfer.Prog.models_empty q68.stage) q167 :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q217) _ (@Transfer.Prog.models_push _ _ _ q49 _ x _ _ q162 (Rep.reidx q48 q68)) :); have q219 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q29
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q26) (hit x) ((fun i => ⟨PUnit.unit, Nat.cast 2 ^ q4 (q9.run (q46.run (q68.run i)))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => Std.target
          fun i_1 => (q47 (q68.run i) i_1).1.1) q77 q218 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q26 (hit x)) _ q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (hit x)) _
          (fun i => (Std.target fun i_1 => (q47 (q68.run i) i_1).1.1).val) q168 q220 :); have q222 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q221 :); have q225 := (fun (q223 : ShelfModel.Sample) => @q0 _ _ (q10 (q46.run
          (q68.run q223))) (q11 (q46.run (q68.run q223))) (q14 (q46.run (q68.run q223))) (q47 (q68.run q223)) (q69 q223) :); have q226 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q99 q222) q225 :);
          (Transfer.doneBase q68.stage _ q226 :) :); (Transfer.discharge _ _ q43 _ _ q67 q227 :) :); (Transfer.discharge _ _ q49 _ _ q45 q228 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q229 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q231 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q233 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q234 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q236 :)
        exact Transfer.doneClose _ _ q238); clear J A p keep L j t l x z; intro t L l J A x j)
    rw [dif_pos l]
    apply Std.hit (fun i => (x i).1.1) _ t _ l
    intro i lt; simp [lt]

end Barrier
end OAI.NumberTheory.EllipticRank.SAM
