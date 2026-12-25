-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Power
public import OAI.NumberTheory.EllipticRank.SAM.DAG

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Zig

namespace Std

def Window (U : Type) : ℕ → Type
  | 0 => Unit
  | i+1 => U × Window U i × Window U i

variable {U J : Type} {k : ℕ}

instance [Nonempty U] (i : ℕ) : Nonempty (Window U i) := by
  induction i <;> rw [Window] <;> infer_instance

instance [Finite U] (i : ℕ) : Finite (Window U i) := by
  induction i <;> rw [Window] <;> infer_instance

theorem card (i : ℕ) : Nat.card (Window U i) = Nat.card U ^ (2^i-1) := by
  induction i with
  | zero => simp [Window]
  | succ i ih =>
    have : 0 < 2^i := by positivity
    rw [Window,Nat.card_prod,Nat.card_prod,ih,←pow_add,←pow_succ',pow_succ 2]
    congr 1; omega

abbrev Key (J : Type) := J × Bool × Bool
abbrev Ticket (k : ℕ) (J : Type) := Fin k × (Fin k → Key J × Bool)

def net (c : J → Equiv.Perm U) (g : U → Ticket k J) :
    (i : ℕ) → U → Equiv.Perm (Window U i)
  | 0, _ => .refl _
  | i+1, u => Path.follow (Path.stepK (move (net c g i) c)) (g u).2 (g u).1.val

abbrev Dice (U J : Type) (k h : ℕ) := Key J × (Fin k × U × Window U h)
abbrev State (U : Type) := Σ i : ℕ, ℕ × Window U i

variable {h : ℕ}

open OAI.NumberTheory.EllipticRank.SAM.Std Classical

def select (i : ℕ) : Dice U J k h → Fin k × U × Window U i :=
  if g : ∃ f : Dice U J k h → Fin k × U × Window U i, OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f then g.choose
  else fun d =>
    have : Nonempty U := ⟨d.2.2.1⟩
    (d.2.1,d.2.2.1,Classical.ofNonempty)

theorem select_balanced [Finite U] {i : ℕ} (l : i ≤ h) :
    OAI.NumberTheory.EllipticRank.SAM.Std.Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) := by
  have e : ∃ f : Dice U J k h → Fin k × U × Window U i, OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f := by
    have d : Nat.card (Window U i) ∣ Nat.card (Window U h) := by
      rw [card,card]; apply pow_dvd_pow; gcongr
    obtain ⟨p,b⟩ := OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.of_dvd d
    exact ⟨_,(OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod (OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod b)).comp OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.snd⟩
  rw [select,dif_pos e]
  exact e.choose_spec

def link (c : J → Equiv.Perm U) (g : U → Ticket k J) (b : Bool)
    (s : State U) (d : Dice U J k h) : State U :=
  match s with
  | ⟨i,0,w⟩ =>
    let a := select i d
    ⟨i+1,a.1.val,a.2.1,a.2.2,w⟩
  | ⟨0,_,_⟩ => s
  | ⟨i+1,t+1,w⟩ =>
    ⟨i+1,t, if b then move (net c g i) c d.1 w else w⟩

def project (w : Window U h) (s : State U) : Window U h :=
  if p : s.1 = h then p ▸ s.2.2 else w

end Std

def Window (U : NSA.Obj.{0}) (i : ℕˢ) : NSA.Obj.{0} := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) i)
def State (U : NSA.Obj.{0}) : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Type) (fun ρ => Std.State (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U)

abbrev Ticket (k : ℕˢ) (J : NSA.Obj.{0}) := TimeTrail k (Key J)
abbrev Dice (U J : NSA.Obj.{0}) (k h : ℕˢ) :=
  Key J ×ᵢ Seat k U (Window U h)

variable {U J : NSA.Obj.{0}} {k h : ℕˢ}

instance [f : HFinite U] (i : ℕˢ) : HFinite (Window U i) := by (suffices q0 : ∀ {U : Type} [f : Finite U] (i : ℕ), Finite (Std.Window U i) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.tr_fact (IsHFinite U) _
                                                                     (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q19 := (fun (q5 : Reidx q1)
                                                                     (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2
                                                                     (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q17 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage i q7) =>
                                                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q10 :);
                                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Window U i) _ (fun i => Std.Window (q2 (q5.run i)) (q7 i))
                                                                     (@Transfer.Prog.models_empty q5.stage) q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) =>
                                                                     @q0 _ (q6 q14) (q7 q14) :); have q16 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Window U i)) _ q13) q15 :); (Transfer.doneBase q5.stage _ q16 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q17 :) :); (Transfer.dischargeProof _ _ _ f _ q4 q19 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
                                                                   exact Transfer.doneClose _ _ q22); clear U instHFiniteWindow f i; intro U f i); infer_instance
instance [e : Nonempty U] (i : ℕˢ) : Nonempty (Window U i) := by (suffices q0 : ∀ {U : Type} [e : Nonempty U] (i : ℕ), Nonempty (Std.Window U i) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q16 := (fun (q4 : Reidx q1)
                                                                       (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2
                                                                       (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q14 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q4.stage i q6) =>
                                                                       have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q9 :);
                                                                       have q12 := (fun (q11 : ShelfModel.Sample) => @q0 _ (q5 q11) (q6 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_nonempty (Window U i) _ q10) q12 :);
                                                                       (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q14 :) :); (Transfer.dischargeProof _ _ _ e _
                                                                       (Transfer.tr_nonempty _ _ q3) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                                                     exact Transfer.doneClose _ _ q20); clear U instNonemptyElWindow e i; intro U e i); infer_instance

theorem card (i : ℕˢ) : hcard (Window U i) = hcard U ^ ((2:ℕˢ)^i - 1) := by
  (suffices q0 : ∀ {U : Type} (i : ℕ), Nat.card (Std.Window U i) = Nat.card U ^ (Nat.cast 2 ^ i - 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q12 : (NSA.Obj.El (fixed ℕ)) := 2 ^ i
      have q13 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (hcard U) (q12 - 1)
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 U) _ q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard U) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q14 :); have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 i q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _
        (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Window U i) _ (fun i => Std.Window (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Window U i)) _ q9 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 i) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q4
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => Nat.cast 2 ^ q4 i)
        (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q1 ℕ 1) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℕ instSubNat q12 1) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q12 - 1) _ (fun i => Nat.cast 2 ^ q4 i - 1) q15 q19 :); have q21 := (Transfer.tr_eq _ _ (hcard
        (Window U i)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q20) :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 q22) (q4 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
      exact Transfer.doneClose _ _ q29); clear U card i; intro U i); exact Std.card _

def cell (i t : ℕˢ) (w : Window U i) : State U := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => (i : ℕ) × ℕ × Std.Window
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) i) (fun ρ => ⟨(delta% (delta% (delta% ρ.1).1).2), ((delta% (delta% ρ.1).2), (delta% ρ.2))⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Window U i) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) i) t) w) (State U) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q23 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) =>
                                                         have q21 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 U q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q6
                                                         (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         Std.Window ρ.1.2 ρ.2) _ _ q9 :); have q20 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Std.Window (q6 (q11.run i)) (q2 (q11.run i))) (q13 : Rep q11.stage w q12) =>
                                                         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q6 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q7 q11) :);
                                                         have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q11.run i)) q14 (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                         (fixed ℕ) _ t _ (fun i => q4 (q11.run i)) q15 (Rep.reidx q5 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (Window U i) _ w _ q12 q16 q13 :);
                                                         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Std.State ρ.2) _ _ q14 :); have q19 := (@Transfer.Prog.fits q11.stage
                                                         ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push
                                                         ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (Window U i) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) i) t) w) (State U)
                                                         (fun i => ⟨⟨⟨⟨PUnit.unit, q6 (q11.run i)⟩, q2 (q11.run i)⟩, q4 (q11.run i)⟩, q12 i⟩) q17 q18 :); (Transfer.doneBase q11.stage _ q19 :) :); (Transfer.discharge _ _
                                                         (Window U i) _ _ q10 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                         (@Transfer.tr_std q1 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
                                                       exact Transfer.doneClose _ _ q27))
def priority (U : NSA.Obj.{0}) (k h : ℕˢ) : State U ⟶ᵢ fixed ℕ :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.State (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ s => ((delta% (delta% ρ.1).2) - s.fst) * ((delta% ρ.2) + 1) + (delta% s.snd.1)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) h) k) (Arr
    (State U) (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 h q2) => have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q15 := (fun (q6 : ShelfModel.Sample → Type)
         (q7 : Rep q1 U q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ h _ q2 q8 q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q9 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (State U) _ (fun i => Std.State
         (q6 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q11
         (@Transfer.tr_std q1 Type ℕ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.State ρ.1.1.2 → ℕ)
         (fun ρ s => (ρ.1.2 - s.fst) * (ρ.2 + 1) + s.snd.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) h) k) (Arr (State U) (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q6 i⟩, q2 i⟩, q4 i⟩) q10 q13 :); (Transfer.doneBase q1 _ q14 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
       exact Transfer.doneClose _ _ q21))

def tile (U : NSA.Obj.{0}) (i : ℕˢ) :
    HEquiv (Tile U (Window U i)) (Window U (i+1)) := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => (delta% (delta% ρ.1).2) × Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2) × Std.Window (delta% (delta% ρ.1).2)
      (delta% ρ.2) ≃ (delta% (delta% ρ.1).2) × Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2) × Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Equiv.refl ((delta% (delta% ρ.1).2) × Std.Window (delta% (delta% ρ.1).2)
      (delta% ρ.2) × Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) i)
      (HEquiv (Tile U (Window U i)) (Window U (i + 1))) (by
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          let q7 := Window U i
                                                          have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 i q4) =>
                                                            have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 q6 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q8 :);
                                                            have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Std.Window (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q9 :);
                                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Std.Window (q2 i) (q4 i)) q10 q9 :); have q12 := (Transfer.Prog.rep_readType _
                                                            (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj q7 q7) _ (fun i => Std.Window (q2 i)
                                                            (q4 i) × Std.Window (q2 i) (q4 i)) q6 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ (Tile U q7) _ (fun i => q2 i × Std.Window (q2 i) (q4 i) × Std.Window (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q14 :);
                                                            have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                            (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q1 ℕ 1) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q17 :);
                                                            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q4 i + 1) q6 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            Std.Window ρ.1.2 ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Window U (i + 1)) _ (fun i => Std.Window (q2 i)
                                                            (q4 i + 1)) q15 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × Type) × ℕ)
                                                            (fun ρ => ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2 ≃ ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2) (fun ρ => Equiv.refl
                                                            (ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                            (GermKit.U.standard Type) Transfer.Prog.empty U) i) (HEquiv (Tile U q7) (Window U (i + 1))) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q8 q22 :); (Transfer.doneBase q1 _ q23 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
                                                          exact Transfer.doneClose _ _ q28))

def project (w : Window U h) : State U ⟶ᵢ Window U h :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Std.State (delta% (delta% (delta% ρ.1).1).2) → Std.Window (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
    (fun ρ => Std.project (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2)) (Window U h) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) h) w) (Arr (State U) (Window U h)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 h q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _
         (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Std.Window (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage w q10) => have q12 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q4
         (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.2 ρ.2) (Window U h) _ w _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (State U) _ (fun i => Std.State (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Window U h) _ (fun i => Std.Window (q2 (q9.run i)) (q4 (q9.run i))) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
         have q18 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Std.Window ρ.1.2 ρ.2) (fun ρ => Std.State ρ.1.1.2 → Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => Std.project ρ.2) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Std.Window ρ.1.2 ρ.2) (Window U h) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty U) h) w) (Arr (State U) (Window U h)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q10 i⟩) q14 q17 :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.discharge _ _
         (Window U h) _ _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

def select (i : ℕˢ) : Dice U J k h ⟶ᵢ Seat k U (Window U i) :=
  Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Std.Dice (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) → Fin (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × Std.Window (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% ρ.2)) (fun ρ => Std.select (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty U) J) k) h) i) (Arr (Dice U J k h) (Seat k U (Window U i))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       have q56 := fun (q1 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q19 (@Transfer.tr_std q1 Type Bool) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q54 := (fun
         (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q52 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q18 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Key J) _ (fun i => q4 i × Bool × Bool) (@Transfer.Prog.models_empty q1) q23 :); have q50 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 k q7) =>
         have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ (HFin k) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q1) q26 :); have q48 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q1 U q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ U _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 q13 q5 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q7 q14 q8 :);
         have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 q13 q3 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
         (Window U i) _ (fun i => Std.Window (q9 i) (q2 i)) q13 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj U (Window U i)) _
         (fun i => q9 i × Std.Window (q9 i) (q2 i)) q27 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q46 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 h q11) =>
         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q11 q15 q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 q16 q3 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ h _ q11 q13 q12 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Window U h) _ (fun i => Std.Window (q9 i)
         (q11 i)) q13 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj U (Window U h)) _ (fun i => q9 i × Std.Window (q9 i)
         (q11 i)) q27 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Seat k U (Window U h)) _ (fun i => Fin (q7 i) × q9 i × Std.Window
         (q9 i) (q11 i)) q24 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Dice U J k h) _ (fun i => (q4 i × Bool × Bool) × Fin
         (q7 i) × q9 i × Std.Window (q9 i) (q11 i)) (@Transfer.Prog.models_empty q1) q35 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Seat k U (Window U i)) _ (fun i => Fin (q7 i) × q9 i × Std.Window (q9 i)
         (q2 i)) q36 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ℕ) (fun ρ =>
         Std.Dice ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 → Fin ρ.1.1.2 × ρ.1.1.1.1.2 × Std.Window ρ.1.1.1.1.2 ρ.2) (fun ρ => Std.select ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
         (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
         Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty U) J) k) h) i) (Arr (Dice U J k h) (Seat k U (Window U i))) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q9 i⟩, q4 i⟩, q7 i⟩, q11 i⟩, q2 i⟩) q17 q44 :);
         (Transfer.doneBase q1 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :)
       exact Transfer.doneClose _ _ q56))

def key : Dice U J k h ⟶ᵢ Key J := Transfer.Prog.read ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × ℕ) (fun ρ => ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Bool) × Fin
  (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) × Std.Window (delta% (delta% ρ.1).2) (delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Bool) (fun ρ => Prod.fst) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) k) U) h) (Arr (Dice U J k h) (Key J)) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        let q4 := GermKit.U.standard Type
                                        have q45 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
                                          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q15 (@Transfer.tr_std q1 Type Bool) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          ρ.1.2 × ρ.2) _ _ q16 :); have q43 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q11 q17 :); have q19 := (Transfer.Prog.rep_readType _
                                          (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q2 i × Bool × Bool) (@Transfer.Prog.models_empty q1) q19 :); have q41 := (fun
                                          (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 k q5) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q5 q11 q6 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                          (fixed ℕ) _ k _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                          (HFin k) _ (fun i => Fin (q5 i)) (@Transfer.Prog.models_empty q1) q22 :); have q39 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 U q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                          Type) q4 _ U _ q7 q12 q8 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q37 := (fun (q9 : ShelfModel.Sample → ℕ)
                                          (q10 : Rep q1 h q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q9 q13 q10 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q9 q24 q10 :);
                                          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Window U h) _ (fun i => Std.Window (q7 i)
                                          (q9 i)) q24 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U (Window U h)) _ (fun i =>
                                          q7 i × Std.Window (q7 i) (q9 i)) q23 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Seat k U
                                          (Window U h)) _ (fun i => Fin (q5 i) × q7 i × Std.Window (q7 i) (q9 i)) q20 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :);
                                          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Dice U J k h) _ (fun i => (q2 i × Bool × Bool) × Fin (q5 i) × q7 i × Std.Window (q7 i) (q9 i)) (@Transfer.Prog.models_empty q1) q32 :);
                                          have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q2 i × Bool × Bool) q33 q19 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :);
                                          have q36 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × ℕ) (fun ρ =>
                                          (ρ.1.1.1.2 × Bool × Bool) × Fin ρ.1.1.2 × ρ.1.2 × Std.Window ρ.1.2 ρ.2 → ρ.1.1.1.2 × Bool × Bool) (fun ρ => Prod.fst) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => ℕ)
                                          (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                          Type) q4 Transfer.Prog.empty J) k) U) h) (Arr (Dice U J k h) (Key J)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 i⟩, q5 i⟩, q7 i⟩, q9 i⟩) q14 q35 :); (Transfer.doneBase q1 _ q36 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                          (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :)
                                        exact Transfer.doneClose _ _ q45))

variable (c : Net U J) (g : U ⟶ᵢ Ticket k J)

def link (h : ℕˢ) (b : Bit) : Op (State U) (Dice U J k h) :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Fin
    (delta% (delta% (delta% ρ.1).1).2) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Bool) × Bool))) × Bool) (fun ρ => Std.State
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → Std.Dice (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Std.State (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (fun ρ => Std.link
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Fin
    (delta% (delta% (delta% ρ.1).1).2) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Bool) × Bool))) (fun ρ => Bool) Bit (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Fin (delta% (delta% (delta% ρ.1).1).2) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Bool) × Bool)) (Arr U (Ticket k J))
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Net U J)
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) J) k) h) c) g) b) (Op (State U) (Dice U J k h)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q82 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ U _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q5 i ≃ q5 i) q7 q10 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q81 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage c q14) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
         q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q13.stage)
         (@Transfer.tr_std q13.stage Type Bool) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q23 (@Transfer.tr_std q13.stage Type Bool) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :);
         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q2 (q13.run i) × Bool × Bool) (@Transfer.Prog.models_empty q13.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _
         (fun i => Bool) q28 (@Transfer.tr_std q13.stage Type Bool) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q79 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13.stage k q16) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q16 i)) (@Transfer.Prog.models_empty q13.stage) q20 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i =>
         (q2 (q13.run i) × Bool × Bool) × Bool) q21 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin
         (q16 i) → (q2 (q13.run i) × Bool × Bool) × Bool) q21 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin
         (q16 i) × (Fin (q16 i) → (q2 (q13.run i) × Bool × Bool) × Bool)) q18 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q77 := (fun (q37 : Reidx q13.stage) (q38 : (i : ShelfModel.Sample) → q5
         (q13.run (q37.run i)) → Fin (q16 (q37.run i)) × (Fin (q16 (q37.run i)) → (q2 (q13.run (q37.run i)) × Bool × Bool) × Bool)) (q39 : Rep q37.stage g q38) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i =>
         q5 (q13.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q6 q13) q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run (q37.run i))) q44 (Rep.reidx
         (Rep.reidx q3 q13) q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q16 (q37.run i)) q45 (Rep.reidx q17 q37) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _
         (fun i => Std.State (q5 (q13.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run
         (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q13) q37) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q52
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type Bool))
         (@Transfer.tr_std q37.stage Type Bool))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q2 (q13.run
         (q37.run i)) × Bool × Bool) (@Transfer.Prog.models_empty q37.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q16 (q37.run i)) (@Transfer.Prog.models_empty q37.stage)
         (Rep.reidx q17 q37) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q16 (q37.run i)))
         (@Transfer.Prog.models_empty q37.stage) q57 :); have q75 := (fun (q40 : ShelfModel.Sample → Bool) (q41 : Rep q37.stage b q40) => have q73 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q37.stage h q42) =>
         have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q42 q46 q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q14 (q37.run i)) q47
         (@Rep.reidx _ _ _ c q14 q15 q37) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) (Arr U (Ticket k J)) _ g _ q38 q48 q39 :);
         have q50 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ q40 q49 q41 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q42 q44 q43 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Std.Window ρ.1.2 ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Window U h) _ (fun i => Std.Window (q5 (q13.run (q37.run i))) (q42 i)) q44 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U (Window U h)) _ (fun i => q5 (q13.run (q37.run i)) × Std.Window (q5 (q13.run (q37.run i))) (q42 i)) q58 q62 :);
         have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Seat k U (Window U h)) _ (fun i => Fin (q16 (q37.run i)) × q5 (q13.run
         (q37.run i)) × Std.Window (q5 (q13.run (q37.run i))) (q42 i)) q55 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Dice U J k h) _
         (fun i => (q2 (q13.run (q37.run i)) × Bool × Bool) × Fin (q16 (q37.run i)) × q5 (q13.run (q37.run i)) × Std.Window (q5 (q13.run (q37.run i))) (q42 i)) (@Transfer.Prog.models_empty q37.stage) q66 :);
         have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q5 (q13.run (q37.run i)))) q67 (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (Dice U J k h) (State U)) _ (fun i => (q2 (q13.run (q37.run i)) × Bool × Bool) × Fin (q16 (q37.run i)) × q5 (q13.run
         (q37.run i)) × Std.Window (q5 (q13.run (q37.run i))) (q42 i) → Std.State (q5 (q13.run (q37.run i)))) q51 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :);
         have q72 := (@Transfer.Prog.fits q37.stage
         ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) × Bool) (fun ρ =>
         Std.State ρ.1.1.1.1.1.1.2 → Std.Dice ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 → Std.State ρ.1.1.1.1.1.1.2) (fun ρ => Std.link ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) (fun ρ => Bool) Bit (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) (Arr U (Ticket k J)) (Transfer.Prog.push
         ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) h) c) g) b) (Op (State U)
         (Dice U J k h)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q5 (q13.run (q37.run i))⟩, q2 (q13.run (q37.run i))⟩, q16 (q37.run i)⟩, q42 i⟩, q14 (q37.run i)⟩, q38 i⟩, q40 i⟩) q50 q71 :); (Transfer.doneBase q37.stage _ q72 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage Type ℕ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage Type Bool) q75 :) :); (Transfer.discharge _ _ (Arr U (Ticket k J)) _ _ q36 q77 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q79 :) :); (Transfer.discharge _ _ (Net U J) _ _ q12 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q84 :)
       exact Transfer.doneClose _ _ q86))

def net (i : ℕˢ) : Net (Window U i) U := Transfer.Prog.read
  ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Fin
  (delta% (delta% ρ.1).2) × (Fin (delta% (delta% ρ.1).2) → ((delta% (delta% (delta% ρ.1).1).2) × Bool × Bool) × Bool))) × ℕ) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Equiv.Perm (Std.Window
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% ρ.2))) (fun ρ => Std.net (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Fin
  (delta% (delta% ρ.1).2) × (Fin (delta% (delta% ρ.1).2) → ((delta% (delta% (delta% ρ.1).1).2) × Bool × Bool) × Bool))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Fin
  (delta% (delta% ρ.1).2) × (Fin (delta% (delta% ρ.1).2) → ((delta% (delta% (delta% ρ.1).1).2) × Bool × Bool) × Bool)) (Arr U (Ticket k J)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
  (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (Net U J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) J) k) c) g) i) (Net (Window U i) U) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              let q4 := GermKit.U.standard Type
                                              have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q63 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5
                                                (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q5 i ≃ q5 i) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 → ρ.2) _ _ q11 :); have q62 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage c q14) =>
                                                have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :);
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :);
                                                have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :);
                                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q23 (@Transfer.tr_std q13.stage Type Bool) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _
                                                (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q2 (q13.run i) × Bool × Bool)
                                                (@Transfer.Prog.models_empty q13.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q28 (@Transfer.tr_std q13.stage Type Bool) :);
                                                have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q60 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13.stage k q16) =>
                                                have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q16 i)) (@Transfer.Prog.models_empty q13.stage) q20 :);
                                                have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q2 (q13.run i) × Bool × Bool) × Bool) q21 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q16 i) → (q2 (q13.run i) × Bool × Bool) × Bool) q21 q32 :);
                                                have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin (q16 i) × (Fin
                                                (q16 i) → (q2 (q13.run i) × Bool × Bool) × Bool)) q18 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q58 := (fun (q37 : Reidx q13.stage)
                                                (q38 : (i : ShelfModel.Sample) → q5 (q13.run (q37.run i)) → Fin (q16 (q37.run i)) × (Fin (q16 (q37.run i)) → (q2 (q13.run (q37.run i)) × Bool × Bool) × Bool)) (q39 : Rep q37.stage g q38) =>
                                                have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q6 q13) q37) :);
                                                have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q13.run (q37.run i))) q42 (Rep.reidx (Rep.reidx q3 q13) q37) :); have q44 := (Transfer.Prog.models_push _
                                                (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q16 (q37.run i)) q43 (Rep.reidx q17 q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net U J) _ c _ (fun i => q14
                                                (q37.run i)) q44 (@Rep.reidx _ _ _ c q14 q15 q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) (Arr U
                                                (Ticket k J)) _ g _ q38 q45 q39 :); have q56 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q37.stage i q40) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ i _ q40 q46 q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q40 q42 q41 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Std.Window ρ.1.2 ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Window U i) _ (fun i => Std.Window (q5 (q13.run (q37.run i))) (q40 i))
                                                (@Transfer.Prog.models_empty q37.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Window U i) _ (fun i => Std.Window (q5 (q13.run (q37.run i)))
                                                (q40 i)) q50 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm (Window U i)) _ (fun i =>
                                                Std.Window (q5 (q13.run (q37.run i))) (q40 i) ≃ Std.Window (q5 (q13.run (q37.run i))) (q40 i)) q42 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :);
                                                have q55 := (@Transfer.Prog.fits q37.stage
                                                ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) × ℕ) (fun ρ =>
                                                ρ.1.1.1.1.1.2 → Equiv.Perm (Std.Window ρ.1.1.1.1.1.2 ρ.2)) (fun ρ => Std.net ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) (fun ρ => ℕ) (fixed ℕ)
                                                (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) (Arr U
                                                (Ticket k J)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net U J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) c) g) i) (Net
                                                (Window U i) U) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q5 (q13.run (q37.run i))⟩, q2 (q13.run (q37.run i))⟩, q16 (q37.run i)⟩, q14 (q37.run i)⟩, q38 i⟩, q40 i⟩) q47 q54 :);
                                                (Transfer.doneBase q37.stage _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage Type ℕ) q56 :) :); (Transfer.discharge _ _ (Arr U (Ticket k J)) _ _ q36 q58 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q60 :) :); (Transfer.discharge _ _ (Net U J) _ _ q12 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :)
                                              exact Transfer.doneClose _ _ q67))

set_option maxHeartbeats 4000000 in
theorem net_step (i : ℕˢ) (w : Tile U (Window U i)) (u : U) :
    net c g (i+1) u (tile U i w) =
      tile U i (stroll k (move (net c g i) c) (g u) w) := by
  (suffices q0 : ∀ {U : Type} (i : ℕ) {J : Type} {k : ℕ} (c : J → U ≃ U) (g : U → Fin k × (Fin k → (J × Bool × Bool) × Bool)) (u : U) (w : U × Std.Window U i × Std.Window U i), DFunLike.coe (Std.net c g (i + 1) u) (DFunLike.coe (Equiv.refl
     (U × Std.Window U i × Std.Window U i)) w) = DFunLike.coe (Equiv.refl (U × Std.Window U i × Std.Window U i)) (DFunLike.coe ((fun z => Path.follow (Path.stepK (Std.move (Std.net c g i) c)) z.2 z.1.val) (g u)) w) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q20 := Net U J
      let q29 := ProdObj Bit Bit
      let q44 := Arr U (Ticket k J)
      let q51 := Window U i
      let q55 := ProdObj q51 q51
      let q61 := Tile U q51
      let q62 := i + 1
      let q63 := Window U q62
      let q64 := HPerm q63
      let q65 := net c g q62
      let q66 := ieval q65 u
      let q67 := tile U i
      have q68 := @HEquiv.eval._proof_1 q63 q63 q66 (HEquiv.eval q67 w)
      have q140 := fun (q76 : ShelfModel.Stage) => have q138 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 J q77) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q77 (@Transfer.Prog.models_empty q76) q78 :);
        have q136 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q76 U q79) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q79 (@Transfer.Prog.models_empty q76) q80 :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ U _ q79 q82 q80 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q79 i ≃ q79 i) q81 q84 :);
        have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q135 := (fun (q87 : Reidx q76) (q88 : (i : ShelfModel.Sample) → q77 (q87.run i) → q79 (q87.run i) ≃ q79 (q87.run i)) (q89 : Rep q87.stage c q88) =>
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q79 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q80 q87) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
        q77 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q78 q87) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q87.stage)
        (@Transfer.tr_std q87.stage Type Bool) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q97 (@Transfer.tr_std q87.stage Type Bool) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Bool × Bool) q96 q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q77 (q87.run i) × Bool × Bool) (@Transfer.Prog.models_empty q87.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _
        (fun i => Bool) q102 (@Transfer.tr_std q87.stage Type Bool) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q103 :); have q133 := (fun (q90 : ShelfModel.Sample → ℕ) (q91 : Rep q87.stage k q90) =>
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q90 (@Transfer.Prog.models_empty q87.stage) q91 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q90 i)) (@Transfer.Prog.models_empty q87.stage) q94 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i =>
        (q77 (q87.run i) × Bool × Bool) × Bool) q95 q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin
        (q90 i) → (q77 (q87.run i) × Bool × Bool) × Bool) q95 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i =>
        Fin (q90 i) × (Fin (q90 i) → (q77 (q87.run i) × Bool × Bool) × Bool)) q92 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q132 := (fun (q111 : Reidx q87.stage)
        (q112 : (i : ShelfModel.Sample) → q79 (q87.run (q111.run i)) → Fin (q90 (q111.run i)) × (Fin (q90 (q111.run i)) → (q77 (q87.run (q111.run i)) × Bool × Bool) × Bool)) (q113 : Rep q111.stage g q112) =>
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q79 (q87.run (q111.run i))) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx (Rep.reidx q80 q87) q111) :); have q117 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ J _ (fun i => q77 (q87.run (q111.run i))) q116 (Rep.reidx (Rep.reidx q78 q87) q111) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q90 (q111.run i)) q117
        (Rep.reidx q91 q111) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 _ c _ (fun i => q88 (q111.run i)) q118 (@Rep.reidx _ q20 _ c q88 q89 q111) :); have q120 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ q112 q119 q113 :); have q130 := (fun (q114 : ShelfModel.Sample → ℕ) (q115 : Rep q111.stage q62 q114) =>
        have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q62 _ q114 q120 q115 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q62 _ q114 q116 q115 :); have q123 := (Transfer.Prog.rep_readType _
        (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => Std.Window (q79 (q87.run (q111.run i))) (q114 i)) (@Transfer.Prog.models_empty q111.stage) q123 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => Std.Window (q79 (q87.run (q111.run i))) (q114 i)) q124 q123 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q125 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q64 _ (fun i => Std.Window (q79 (q87.run (q111.run i))) (q114 i) ≃ Std.Window (q79 (q87.run (q111.run i))) (q114 i)) q116 q126 :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q127 :); have q129 := (@Transfer.Prog.fits q111.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) × ℕ) (fun ρ => ρ.1.1.1.1.1.2 → Equiv.Perm
        (Std.Window ρ.1.1.1.1.1.2 ρ.2)) (fun ρ => Std.net ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) c) g) q62) (Net q63 U) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q79 (q87.run (q111.run i))⟩, q77 (q87.run (q111.run i))⟩, q90 (q111.run i)⟩, q88
        (q111.run i)⟩, q112 i⟩, q114 i⟩) q121 q128 :); (Transfer.doneBase q111.stage _ q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111.stage Type ℕ) q130 :) :); (Transfer.discharge _ _ q44 _ _ q110 q132 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87.stage Type ℕ) q133 :) :); (Transfer.discharge _ _ q20 _ _ q86 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q136 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q138 :)
      let q179 := HEquiv q61 q63
      have q185 := fun (q161 : ShelfModel.Stage) => have q183 := (fun (q162 : ShelfModel.Sample → Type) (q163 : Rep q161 U q162) => have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q162
        (@Transfer.Prog.models_empty q161) q163 :); have q181 := (fun (q164 : ShelfModel.Sample → ℕ) (q165 : Rep q161 i q164) => have q167 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q164 q166 q165 :);
        have q168 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window (q162 i) (q164 i))
        (@Transfer.Prog.models_empty q161) q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window (q162 i) (q164 i)) q169 q168 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => Std.Window (q162 i) (q164 i) × Std.Window (q162 i) (q164 i)) q166 q171 :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q61 _ (fun i => q162 i × Std.Window (q162 i) (q164 i) × Std.Window (q162 i) (q164 i)) (@Transfer.Prog.models_empty q161) q173 :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q62 _ (fun i => q164 i + 1) q166 (@Transfer.Prog.rep_read q161 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ (@Transfer.Prog.models_push q161 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q161 (PUnit.{1}) _ _ _ i _ q164 (@Transfer.Prog.models_empty q161) q165) (@Transfer.tr_std q161 ℕ _))) :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q175 :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => Std.Window (q162 i) (q164 i + 1)) q174 q176 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q177 :);
        have q180 := (@Transfer.Prog.fits q161 ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2 ≃ ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2) (fun ρ => Equiv.refl
        (ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) i) q179 (fun i =>
        ⟨⟨PUnit.unit, q162 i⟩, q164 i⟩) q167 q178 :); (Transfer.doneBase q161 _ q180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q161 Type ℕ) q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q161 (Type 1) Type) q183 :)
      let q191 := TimeTrail k (Key J)
      let q192 := HPerm q61
      let q193 := stroll k (move (net c g i) c)
      let q194 := ieval q193 (ieval g u)
      let q195 := HEquiv.eval q194 w
      have q214 := @stroll._proof_1 q61 (Key J) k (move (net c g i) c)
      have q281 := fun (q217 : ShelfModel.Stage) => have q279 := (fun (q218 : ShelfModel.Sample → Type) (q219 : Rep q217 J q218) => have q222 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q218
        (@Transfer.Prog.models_empty q217) q219 :); have q277 := (fun (q220 : ShelfModel.Sample → Type) (q221 : Rep q217 U q220) => have q223 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q220
        (@Transfer.Prog.models_empty q217) q221 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q220 q223 q221 :); have q225 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q224 :);
        have q226 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q220 i ≃ q220 i) q222 q225 :); have q227 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q226 :); have q276 := (fun (q228 : Reidx q217)
        (q229 : (i : ShelfModel.Sample) → q218 (q228.run i) → q220 (q228.run i) ≃ q220 (q228.run i)) (q230 : Rep q228.stage c q229) => have q233 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q220 (q228.run i))
        (@Transfer.Prog.models_empty q228.stage) (Rep.reidx q221 q228) :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q218 (q228.run i)) (@Transfer.Prog.models_empty q228.stage) (Rep.reidx q219 q228) :);
        have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q228.stage) (@Transfer.tr_std q228.stage Type Bool) :); have q239 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q238 (@Transfer.tr_std q228.stage Type Bool) :); have q240 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _
        (fun i => Bool × Bool) q237 q240 :); have q242 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q218 (q228.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q228.stage) q242 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q243 (@Transfer.tr_std q228.stage Type Bool) :); have q245 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q244 :); have q274 := (fun (q231 : ShelfModel.Sample → ℕ) (q232 : Rep q228.stage k q231) => have q234 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q231
        (@Transfer.Prog.models_empty q228.stage) q232 :); have q235 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q234 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q231 i))
        (@Transfer.Prog.models_empty q228.stage) q235 :); have q246 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q218 (q228.run i) × Bool × Bool) × Bool) q236 q245 :);
        have q247 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q246 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q231 i) → (q218
        (q228.run i) × Bool × Bool) × Bool) q236 q247 :); have q249 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q248 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin
        (q231 i) × (Fin (q231 i) → (q218 (q228.run i) × Bool × Bool) × Bool)) q233 q249 :); have q251 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q250 :); have q273 := (fun (q252 : Reidx q228.stage)
        (q253 : (i : ShelfModel.Sample) → q220 (q228.run (q252.run i)) → Fin (q231 (q252.run i)) × (Fin (q231 (q252.run i)) → (q218 (q228.run (q252.run i)) × Bool × Bool) × Bool)) (q254 : Rep q252.stage g q253) =>
        have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q220 (q228.run (q252.run i))) (@Transfer.Prog.models_empty q252.stage) (Rep.reidx (Rep.reidx q221 q228) q252) :); have q258 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ J _ (fun i => q218 (q228.run (q252.run i))) q257 (Rep.reidx (Rep.reidx q219 q228) q252) :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q231 (q252.run i)) q258
        (Rep.reidx q232 q252) :); have q260 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 _ c _ (fun i => q229 (q252.run i)) q259 (@Rep.reidx _ q20 _ c q229 q230 q252) :); have q261 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ q253 q260 q254 :); have q271 := (fun (q255 : ShelfModel.Sample → ℕ) (q256 : Rep q252.stage i q255) =>
        have q262 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q255 q261 q256 :); have q263 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q255 q257 q256 :); have q264 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q263 :); have q265 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window (q220 (q228.run (q252.run i))) (q255 i)) (@Transfer.Prog.models_empty q252.stage) q264 :);
        have q266 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window (q220 (q228.run (q252.run i))) (q255 i)) q265 q264 :); have q267 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q266 :);
        have q268 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q51) _ (fun i => Std.Window (q220 (q228.run (q252.run i))) (q255 i) ≃ Std.Window (q220 (q228.run (q252.run i))) (q255 i)) q257 q267 :);
        have q269 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q268 :); have q270 := (@Transfer.Prog.fits q252.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) × ℕ) (fun ρ => ρ.1.1.1.1.1.2 → Equiv.Perm
        (Std.Window ρ.1.1.1.1.1.2 ρ.2)) (fun ρ => Std.net ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) c) g) i) (Net q51 U) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q220 (q228.run (q252.run i))⟩, q218 (q228.run (q252.run i))⟩, q231 (q252.run i)⟩, q229
        (q252.run i)⟩, q253 i⟩, q255 i⟩) q262 q269 :); (Transfer.doneBase q252.stage _ q270 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q252.stage Type ℕ) q271 :) :); (Transfer.discharge _ _ q44 _ _ q251 q273 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q228.stage Type ℕ) q274 :) :); (Transfer.discharge _ _ q20 _ _ q227 q276 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q217 (Type 1) Type) q277 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q217 (Type 1) Type) q279 :)
      have q321 := fun (q1 : ShelfModel.Stage) => have q319 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q317 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 i q5) =>
        have q315 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (HPerm U) _ (fun i => q2 i ≃ q2 i) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q313 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 k q9) => have q312 := (fun
        (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q7 (q17.run i) → q2 (q17.run i) ≃ q2 (q17.run i)) (q19 : Rep q17.stage c q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run i))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q10 q17) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q9 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q8 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i =>
        Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q26 (@Transfer.tr_std q17.stage Type Bool) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Bool × Bool) q25 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q7 (q17.run i) × Bool × Bool) (@Transfer.Prog.models_empty q17.stage) q31 :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q32 (@Transfer.tr_std q17.stage Type Bool) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (Hop (Key J)) _ (fun i => (q7 (q17.run i) × Bool × Bool) × Bool) q24 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k
        (Key J)) _ (fun i => Fin (q9 (q17.run i)) → (q7 (q17.run i) × Bool × Bool) × Bool) q24 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Ticket k J) _ (fun i => Fin (q9 (q17.run i)) × (Fin (q9 (q17.run i)) → (q7 (q17.run i) × Bool × Bool) × Bool)) q21 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q311 := (fun
        (q41 : Reidx q17.stage) (q42 : (i : ShelfModel.Sample) → q2 (q17.run (q41.run i)) → Fin (q9 (q17.run (q41.run i))) × (Fin (q9 (q17.run (q41.run i))) → (q7 (q17.run (q41.run i)) × Bool × Bool) × Bool)) (q43 : Rep q41.stage g q42) =>
        have q309 := (fun (q45 : Reidx q41.stage) (q46 : (i : ShelfModel.Sample) → q2 (q17.run (q41.run (q45.run i)))) (q47 : Rep q45.stage u q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run
        (q41.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q41) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q5 (q17.run (q41.run
        (q45.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q41) q45) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _
        (fun i => Std.Window (q2 (q17.run (q41.run (q45.run i)))) (q5 (q17.run (q41.run (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window
        (q2 (q17.run (q41.run (q45.run i)))) (q5 (q17.run (q41.run (q45.run i))))) q52 q50 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _
        (fun i => Std.Window (q2 (q17.run (q41.run (q45.run i)))) (q5 (q17.run (q41.run (q45.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run i)))) (q5 (q17.run (q41.run (q45.run i))))) q48 q54 :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q143 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q41) q45 :); have q308 := (fun (q58 : Reidx q45.stage) (q59 : (i : ShelfModel.Sample) → q2 (q17.run
        (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i)))))) (q60 : Rep q58.stage w q59) => have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ i _ _
        (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q41) q45) q58)) (@Transfer.tr_std _ ℕ _)) :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q41) q45) q58 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q41.run (q45.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q62 _ (fun i => q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1) q71 q69 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q63 _ (fun i => Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)) (@Transfer.Prog.models_empty q58.stage) q73 :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q63 _ (fun i => Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)) q74 q73 :); have q141 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q17) q41) q45) q58 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q17.run (q41.run (q45.run (q58.run i))))) q71 q141 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ (fun i => q9 (q17.run (q41.run (q45.run (q58.run i))))) q142 (Rep.reidx q143 q58) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 _ c _ (fun i => q18 (q41.run (q45.run
        (q58.run i)))) q144 (@Rep.reidx _ q20 _ c _ (@Rep.reidx _ q20 _ c _ (@Rep.reidx _ q20 _ c q18 q19 q41) q45) q58) :); have q146 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ (fun i => q42 (q45.run (q58.run i))) q145 (@Rep.reidx _ q44 _ g _ (@Rep.reidx _ q44 _ g q42 q43 q45) q58) :); have q147 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q62 _ (fun i => q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1) q146 q69 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q140) _ q147 :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q64 _ (fun i => Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1) ≃ Std.Window (q2 (q17.run (q41.run (q45.run
        (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)) q71 (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q150 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr U q64) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q64) q65 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q41.run (q45.run
        (q58.run i))))⟩, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1) ≃ Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i)))) + 1)⟩) (fun i => Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)) q149 q148 :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) U _ u _ (fun i => q46 (q58.run i)) q150 (Rep.reidx q47 q58) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 U q64 q65 u) _ q151 :); have q153 := (@Transfer.Prog.models_push q58.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q63 q63) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q63) q63) q66
        (fun i => ⟨⟨PUnit.unit, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)⟩, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i)))) + 1)⟩) (fun i => Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1) (q46 (q58.run i))) q75 q152 :); have q154 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q71 (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q41) q45) q58))) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => Std.Window (q2
        (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) q154 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q71 (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q17) q41) q45) q58))) :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => Std.Window (q2 (q17.run (q41.run
        (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) q71 q156 :);
        have q158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q61 _ (fun i => q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run
        (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))))
        (@Transfer.Prog.models_empty q58.stage) q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i)))) + 1)) q159 q73 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q185) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q71 (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q17) q41) q45) q58)) :); have q187 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q179 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q61) q63) q67 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run
        (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i)))) + 1)⟩) (fun i => Equiv.refl (q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run
        (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))))) q160 q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q61 _ w _ q59 q187 q60 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 q61 q63 q67 w) _ q188 :); have q190 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q63 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q63 q63) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q63) q63) q66)
        (HEquiv.eval q67 w) (fun i => ⟨⟨⟨PUnit.unit, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)⟩, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run
        (q41.run (q45.run (q58.run i)))) + 1)⟩, Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1) (q46 (q58.run i))⟩) (fun i => DFunLike.coe (Equiv.refl (q2 (q17.run
        (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i))))))) (q59 i)) q153 q189 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage Type Bool) :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q196 (@Transfer.tr_std q58.stage Type Bool) :); have q198 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q197 :);
        have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q17.run (q41.run (q45.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q141 :); have q200 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q29 _ (fun i => Bool × Bool) q199 q198 :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q7 (q17.run
        (q41.run (q45.run (q58.run i)))) × Bool × Bool) (@Transfer.Prog.models_empty q58.stage) q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q202 (@Transfer.tr_std q58.stage Type Bool) :);
        have q204 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))))
        (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q143 q58))) :);
        have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool) × Bool) q205 q204 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))) → (q7 (q17.run (q41.run (q45.run
        (q58.run i)))) × Bool × Bool) × Bool) q205 q207 :); have q209 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q208 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q191 _ (fun i => Fin (q9 (q17.run
        (q41.run (q45.run (q58.run i))))) × (Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))) → (q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool) × Bool)) (@Transfer.Prog.models_empty q58.stage) q209 :);
        have q211 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q61 _ (fun i => q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) q159 q158 :); have q212 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q211 :);
        have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q192 _ (fun i => q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) ≃ q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i)))))
        (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) q210 q212 :); have q215 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q51 _ (fun i => Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) q71 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q71
        (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q41) q45) q58))) :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q17.run (q41.run (q45.run (q58.run i))))) q215 q141 :);
        have q282 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q281) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q146 (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q41) q45) q58)) :);
        have q283 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net q51 U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q51) J) (net c g i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q41.run (q45.run
        (q58.run i))))⟩, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩, q7 (q17.run (q41.run (q45.run (q58.run i))))⟩) (fun i => Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42
        (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) q216 q282 :); have q284 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q20 _ c _ (fun i => q18 (q41.run (q45.run (q58.run i)))) q283
        (@Rep.reidx _ q20 _ c _ (@Rep.reidx _ q20 _ c _ (@Rep.reidx _ q20 _ c q18 q19 q41) q45) q58) :); have q285 := (Transfer.Prog.rep_read _ _ _ _ _ (@move._proof_1 U q51 J (net c g i) c) _ q284 :);
        have q286 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q17.run (q41.run (q45.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q143 q58) :);
        have q287 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool) q286 q201 :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q61 _
        (fun i => q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5
        (q17.run (q41.run (q45.run (q58.run i)))))) q287 q158 :); have q289 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 ≃ ρ.2) (Net q61 (Key J)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Key J)) q61) (move (net c g i) c)
        (fun i => ⟨⟨⟨PUnit.unit, q9 (q17.run (q41.run (q45.run (q58.run i))))⟩, q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool⟩, q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run
        (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩) (fun i => Std.move (Std.net (q18 (q41.run (q45.run
        (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) (q18 (q41.run (q45.run (q58.run i))))) q288 q285 :); have q290 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr q191 q192) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q191) q192) q193 (fun i => ⟨⟨PUnit.unit, Fin (q9 (q17.run
        (q41.run (q45.run (q58.run i))))) × (Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))) → (q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool) × Bool)⟩, q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run
        (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) ≃ q2 (q17.run (q41.run (q45.run
        (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩)
        (fun i z => Path.follow (Path.stepK (Std.move (Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) (q18 (q41.run (q45.run (q58.run i)))))) z.2 z.1.val) q213
        (Transfer.Prog.rep_read _ _ _ _ _ q214 _ q289) :); have q291 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))) × (Fin (q9 (q17.run (q41.run (q45.run
        (q58.run i))))) → (q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool) × Bool)) q71 q209 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q44 _ g _ (fun i => q42 (q45.run (q58.run i))) q291 (Rep.reidx
        (@Rep.reidx _ q44 _ g q42 q43 q45) q58) :); have q293 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ u _ (fun i => q46 (q58.run i)) q292 (Rep.reidx q47 q58) :); have q294 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 U (Ticket k J) g u) _ q293 :); have q295 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q191 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q191 q192) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q191) q192) q193)
        (ieval g u) (fun i => ⟨⟨⟨PUnit.unit, Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))) × (Fin (q9 (q17.run (q41.run (q45.run (q58.run i))))) → (q7 (q17.run (q41.run (q45.run (q58.run i)))) × Bool × Bool) × Bool)⟩, q2 (q17.run
        (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i))))) ≃ q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i)))))
        (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩, fun z => Path.follow (Path.stepK (Std.move (Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) (q18 (q41.run
        (q45.run (q58.run i)))))) z.2 z.1.val⟩) (fun i => q42 (q45.run (q58.run i)) (q46 (q58.run i))) q290 q294 :); have q296 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q191 q192 q193 (ieval g u)) _ q295 :);
        have q297 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q61 q61) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q61) q61) q194 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window
        (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩, q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))⟩) (fun i => Path.follow (Path.stepK (Std.move (Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run
        (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) (q18 (q41.run (q45.run (q58.run i)))))) (q42 (q45.run (q58.run i)) (q46 (q58.run i))).2 (q42 (q45.run (q58.run i)) (q46 (q58.run i))).1.val) q211 q296 :);
        have q298 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q61 _ w _ q59 q297 q60 :); have q299 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q61 q61 q194 w) _ q298 :);
        have q300 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q179
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q61) q63) q67) q195 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q41.run (q45.run
        (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run
        (q58.run i)))))⟩, Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i)))) + 1)⟩, Equiv.refl (q2 (q17.run (q41.run (q45.run (q58.run i)))) × Std.Window (q2 (q17.run (q41.run (q45.run
        (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))) × Std.Window (q2 (q17.run (q41.run (q45.run (q58.run i))))) (q5 (q17.run (q41.run (q45.run (q58.run i))))))⟩) (fun i => DFunLike.coe (Path.follow (Path.stepK (Std.move
        (Std.net (q18 (q41.run (q45.run (q58.run i)))) (q42 (q45.run (q58.run i))) (q5 (q17.run (q41.run (q45.run (q58.run i)))))) (q18 (q41.run (q45.run (q58.run i)))))) (q42 (q45.run (q58.run i)) (q46 (q58.run i))).2 (q42 (q45.run
        (q58.run i)) (q46 (q58.run i))).1.val) (q59 i)) q187 q299 :); have q301 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q61 q63 q67 q195) _ q300 :); have q302 := (Transfer.tr_eq _ _ (HEquiv.eval q66 (HEquiv.eval q67 w))
        (HEquiv.eval q67 q195) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q190) q301 :); have q306 := (fun (q303 : ShelfModel.Sample) => let q304 := (q17.run (q41.run (q45.run (q58.run q303))) :); (@q0 (q2 q304) (q5 q304) (q7 q304)
        (q9 q304) (q18 (q41.run (q45.run (q58.run q303)))) (q42 (q45.run (q58.run q303))) (q46 (q58.run q303)) (q59 q303) :) :); (Transfer.doneBase q58.stage _ (Transfer.finish _ _ q302 q306) :) :);
        (Transfer.discharge _ _ q61 _ _ q57 q308 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q17) q41) q309 :) :); (Transfer.discharge _ _ q44 _ _ q40 q311 :) :); (Transfer.discharge _ _ q20 _ _ q16 q312 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q313 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q315 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q317 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q319 :)
      exact Transfer.doneClose _ _ q321); clear U J k c g net_step i w u; intro U i J k c g u w)
  rfl

@[simp] theorem project_cell (w : Window U h) t v :
    project w (cell h t v) = v := by (suffices q0 : ∀ {U : Type} {h : ℕ} (w : Std.Window U h) (t : ℕ) (v : Std.Window U h), Std.project w ⟨h, (t, v)⟩ = v from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q4 := GermKit.U.standard Type
                                         let q13 := Window U h
                                         have q22 := @ieval._proof_1 (State U) q13 (project w) (cell h t v)
                                         let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) h
                                         let q46 := Arr (State U) q13
                                         have q53 := fun (q28 : ShelfModel.Stage) => have q51 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 U q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q29
                                           (@Transfer.Prog.models_empty q28) q30 :); have q49 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28 h q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ h _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q34 :); have q48 := (fun (q36 : Reidx q28) (q37 : (i : ShelfModel.Sample) → Std.Window
                                           (q29 (q36.run i)) (q31 (q36.run i))) (q38 : Rep q36.stage w q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q29 (q36.run i))
                                           (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q30 q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q31 (q36.run i)) q39 (Rep.reidx q32 q36) :);
                                           have q41 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.2 ρ.2) q13 _ w _ q37 q40 q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q29
                                           (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Std.Window (q29
                                           (q36.run i)) (q31 (q36.run i))) q42 (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :);
                                           have q47 := (@Transfer.Prog.fits q36.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Std.Window ρ.1.2 ρ.2) (fun ρ => Std.State ρ.1.1.2 → Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => Std.project ρ.2)
                                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Std.Window ρ.1.2 ρ.2) q13 q45 w) q46 (fun i => ⟨⟨⟨PUnit.unit, q29 (q36.run i)⟩, q31 (q36.run i)⟩, q37 i⟩) q41 q44 :);
                                           (Transfer.doneBase q36.stage _ q47 :) :); (Transfer.discharge _ _ q13 _ _ q35 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q49 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q51 :)
                                         let q55 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q13
                                         have q83 := fun (q57 : ShelfModel.Stage) => have q81 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q57 h q58) => have q79 := (fun (q60 : ShelfModel.Sample → ℕ) (q61 : Rep q57 t q60) =>
                                           have q77 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q57 U q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q62 (@Transfer.Prog.models_empty q57) q63 :);
                                           have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q58 q64 q59 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q65 :); have q76 := (fun
                                           (q67 : Reidx q57) (q68 : (i : ShelfModel.Sample) → Std.Window (q62 (q67.run i)) (q58 (q67.run i))) (q69 : Rep q67.stage v q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _
                                           (fun i => q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q58 (q67.run i)) q70
                                           (Rep.reidx q59 q67) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q60 (q67.run i)) q71 (Rep.reidx q61 q67) :); have q73 := (Transfer.Prog.models_push _
                                           (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q13 _ v _ q68 q72 q69 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Std.State ρ.2) _ _ q70 :); have q75 := (@Transfer.Prog.fits q67.stage
                                           ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push
                                           ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q13 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) q45 t) v) (State U) (fun i =>
                                           ⟨⟨⟨⟨PUnit.unit, q62 (q67.run i)⟩, q58 (q67.run i)⟩, q60 (q67.run i)⟩, q68 i⟩) q73 q74 :); (Transfer.doneBase q67.stage _ q75 :) :); (Transfer.discharge _ _ q13 _ _ q66 q76 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 1) Type) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 Type ℕ) q79 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 Type ℕ) q81 :)
                                         have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q95 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 h q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q5 q7 q6 :);
                                           have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q8 :); have q94 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Std.Window (q2 (q10.run i)) (q5 (q10.run i)))
                                           (q12 : Rep q10.stage w q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
                                           have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q5 (q10.run i)) q16 (Rep.reidx q6 q10) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           Std.Window ρ.1.2 ρ.2) _ _ q17 :); have q92 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage t q14) => have q91 := (fun (q19 : Reidx q10.stage) (q20 : (i : ShelfModel.Sample) → Std.Window
                                           (q2 (q10.run (q19.run i))) (q5 (q10.run (q19.run i)))) (q21 : Rep q19.stage v q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q2 (q10.run
                                           (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q19.stage)
                                           (@Rep.reidx _ q4 _ U _ (Rep.reidx q3 q10) q19))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q10.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage)
                                           (Rep.reidx (Rep.reidx q3 q10) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q5 (q10.run (q19.run i))) q24 (Rep.reidx (Rep.reidx q6 q10) q19) :);
                                           have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Std.Window (q2 (q10.run
                                           (q19.run i))) (q5 (q10.run (q19.run i)))) q23 q26 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ _ _ q13 q45 w _ _ q25
                                           (@Rep.reidx _ q13 _ w q11 q12 q19)) :); have q56 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q46 q55 (project w) (fun i =>
                                           ⟨⟨PUnit.unit, Std.State (q2 (q10.run (q19.run i)))⟩, Std.Window (q2 (q10.run (q19.run i))) (q5 (q10.run (q19.run i)))⟩) (fun i => Std.project (q11 (q19.run i))) q27 q54 :);
                                           have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ (@Transfer.Prog.models_push _ _ _ q13 _ v _ q20 (@Transfer.Prog.models_push _ _ _ _ q45 t _ _ q25
                                           (@Rep.reidx _ _ _ t q14 q15 q19)) q21) :); have q85 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (State U)
                                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q46 q55 (project w)) (cell h t v) (fun i => ⟨⟨⟨PUnit.unit, Std.State (q2 (q10.run (q19.run i)))⟩, Std.Window (q2
                                           (q10.run (q19.run i))) (q5 (q10.run (q19.run i)))⟩, Std.project (q11 (q19.run i))⟩) (fun i => ⟨q5 (q10.run (q19.run i)), (q14 (q19.run i), q20 i)⟩) q56 q84 :); have q86 := (Transfer.tr_eq _ _
                                           (ieval (project w) (cell h t v)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q85) q21 :); have q89 := (fun (q87 : ShelfModel.Sample) => @q0 (q2 (q10.run (q19.run q87))) (q5 (q10.run
                                           (q19.run q87))) (q11 (q19.run q87)) (q14 (q19.run q87)) (q20 q87) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q86 q89) :) :); (Transfer.discharge _ _ q13 _ _ q18 q91 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q92 :) :); (Transfer.discharge _ _ q13 _ _ q9 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 Type ℕ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q97 :)
                                         exact Transfer.doneClose _ _ q99); clear U h project_cell w t v; intro U h w t v); simp [Std.project]

@[simp] theorem priority_cell (k h i t : ℕˢ) w :
    priority U k h (cell i t w) = (h-i)*(k+1)+t := by (suffices q0 : ∀ {U : Type} (h k i t : ℕ) (w : Std.Window U i), (fun (s : Std.State U) => (h - s.fst) * (k + OfNat.ofNat (nat_lit 1)) + s.snd.1) ⟨i, (t, w)⟩ = (h - i) * (k + OfNat.ofNat
                                                         (nat_lit 1)) + t from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          let q4 := GermKit.U.standard Type
                                                          have q19 := @ieval._proof_1 (State U) (fixed ℕ) (priority U k h) (cell i t w)
                                                          have q42 := fun (q22 : ShelfModel.Stage) => have q40 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q22 h q23) => have q38 := (fun (q25 : ShelfModel.Sample → ℕ)
                                                            (q26 : Rep q22 k q25) => have q36 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q22 U q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q27
                                                            (@Transfer.Prog.models_empty q22) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q23 q29 q24 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            ℕ) (fixed ℕ) _ k _ q25 q30 q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q27 i)) (@Transfer.Prog.models_empty q22)
                                                            (@Transfer.Prog.rep_readType q22 _ _ _ _ q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q32 (@Transfer.tr_std q22 Type ℕ) :);
                                                            have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (@Transfer.Prog.fits q22 ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
                                                            Std.State ρ.1.1.2 → ℕ) (fun ρ s => (ρ.1.2 - s.fst) * (ρ.2 + 1) + s.snd.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                            ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) h) k) (Arr (State U) (fixed ℕ)) (fun i =>
                                                            ⟨⟨⟨PUnit.unit, q27 i⟩, q23 i⟩, q25 i⟩) q31 q34 :); (Transfer.doneBase q22 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q36 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q40 :)
                                                          let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) (fixed ℕ)
                                                          have q75 := fun (q49 : ShelfModel.Stage) => have q73 := (fun (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q49 i q50) => have q71 := (fun (q52 : ShelfModel.Sample → ℕ)
                                                            (q53 : Rep q49 t q52) => have q69 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q49 U q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q54
                                                            (@Transfer.Prog.models_empty q49) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q50 q56 q51 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            Std.Window ρ.1.2 ρ.2) _ _ q57 :); have q68 := (fun (q59 : Reidx q49) (q60 : (i : ShelfModel.Sample) → Std.Window (q54 (q59.run i)) (q50 (q59.run i))) (q61 : Rep q59.stage w q60) =>
                                                            have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q54 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q55 q59) :);
                                                            have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q50 (q59.run i)) q62 (Rep.reidx q51 q59) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                            (fixed ℕ) _ t _ (fun i => q52 (q59.run i)) q63 (Rep.reidx q53 q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2)
                                                            (Window U i) _ w _ q60 q64 q61 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Std.State ρ.2) _ _ q62 :); have q67 := (@Transfer.Prog.fits q59.stage
                                                            ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push
                                                            ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (Window U i) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) i) t) w) (State U) (fun i =>
                                                            ⟨⟨⟨⟨PUnit.unit, q54 (q59.run i)⟩, q50 (q59.run i)⟩, q52 (q59.run i)⟩, q60 i⟩) q65 q66 :); (Transfer.doneBase q59.stage _ q67 :) :); (Transfer.discharge _ _
                                                            (Window U i) _ _ q58 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q49 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℕ) q73 :)
                                                          let q81 := k + 1
                                                          have q82 := @instAddHy._proof_1 ℕ instAddNat ((h - i) * q81) t
                                                          have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q106 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 h q5) => have q104 := (fun (q7 : ShelfModel.Sample → ℕ)
                                                            (q8 : Rep q1 k q7) => have q102 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 i q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q9 q13 q10 :);
                                                            have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q14 :); have q100 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 t q11) => have q99 := (fun
                                                            (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Std.Window (q2 (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage w q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Type) q4 _ (State U) _ (fun i => Std.State (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                            (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx q1 q4 _ U q2 q3 q16))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
                                                            (fun i => ℕ) q20 (@Transfer.tr_std q16.stage Type ℕ) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q16.run i))
                                                            (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q5 (q16.run i)) q43
                                                            (Rep.reidx q6 q16) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q16.run i)) q44 (Rep.reidx q8 q16) :);
                                                            have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q45 :); have q48 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                            (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) (fixed ℕ)) q47 (priority U k h) (fun i => ⟨⟨PUnit.unit, Std.State (q2 (q16.run i))⟩, ℕ⟩) (fun i s => (q5 (q16.run i) - s.fst) * (q7
                                                            (q16.run i) + 1) + s.snd.1) q21 q46 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q9 (q16.run i)) q43 (Rep.reidx q10 q16) :);
                                                            have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q11 (q16.run i)) q76 (Rep.reidx q12 q16) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Std.Window ρ.1.1.2 ρ.1.2) (Window U i) _ w _ q17 q77 q18 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q78 :);
                                                            have q80 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (State U) (Transfer.Prog.push
                                                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) (fixed ℕ)) q47 (priority U k h)) (cell i t w) (fun i => ⟨⟨⟨PUnit.unit, Std.State (q2
                                                            (q16.run i))⟩, ℕ⟩, fun s => (q5 (q16.run i) - s.fst) * (q7 (q16.run i) + 1) + s.snd.1⟩) (fun i => ⟨q9 (q16.run i), (q11 (q16.run i), q17 i)⟩) q48 q79 :);
                                                            have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q5 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q6 q16) :);
                                                            have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q9 (q16.run i)) q83 (Rep.reidx q10 q16) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (@instSubHy._proof_1 ℕ instSubNat h i) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (h - i) _ (fun i => q5 (q16.run i) - q9 (q16.run i))
                                                            (@Transfer.Prog.models_empty q16.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q16.run i))
                                                            (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q8 q16) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q87
                                                            (@Transfer.tr_std q16.stage ℕ 1) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q88 :); have q90 := (Transfer.Prog.models_push _
                                                            (fun ρ => ℕ) (fixed ℕ) _ q81 _ (fun i => q7 (q16.run i) + 1) q86 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (h - i) q81) _ q90 :);
                                                            have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((h - i) * q81) _ (fun i => (q5 (q16.run i) - q9 (q16.run i)) * (q7 (q16.run i) + 1))
                                                            (@Transfer.Prog.models_empty q16.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q11 (q16.run i)) q92 (Rep.reidx q12 q16) :);
                                                            have q94 := (Transfer.tr_eq _ _ (ieval (priority U k h) (cell i t w)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q80) (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q93) :);
                                                            have q97 := (fun (q95 : ShelfModel.Sample) => @q0 (q2 (q16.run q95)) (q5 (q16.run q95)) (q7 (q16.run q95)) (q9 (q16.run q95)) (q11 (q16.run q95)) (q17 q95) :);
                                                            (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q94 q97) :) :); (Transfer.discharge _ _ (Window U i) _ _ q15 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q1 Type ℕ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q1 Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q106 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q108 :)
                                                          exact Transfer.doneClose _ _ q110); clear U priority_cell k h i t w; intro U h k i t w); rfl

theorem select_balanced [f : HFinite U] {i : ℕˢ} (l : i ≤ h) :
    Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) := by
  (suffices q0 : ∀ {U : Type} [f : Finite U] {i h : ℕ}, i ≤ h → ∀ {J : Type} {k : ℕ}, Std.Balanced (I := (J × Bool × Bool) × Fin k × U × Std.Window U h) (Std.select i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q33 := Window U h
      let q45 := Seat k U (Window U i)
      let q90 := Arr (Dice U J k h) q45
      have q102 := fun (q47 : ShelfModel.Stage) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q47) (@Transfer.tr_std q47 Type Bool) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q64 (@Transfer.tr_std q47 Type Bool) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q100 := (fun
        (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q47 i q48) => have q98 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q47 J q50) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q50
        (@Transfer.Prog.models_empty q47) q51 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q63 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q50 i × Bool × Bool) (@Transfer.Prog.models_empty q47) q68 :); have q96 := (fun (q52 : ShelfModel.Sample → ℕ)
        (q53 : Rep q47 k q52) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q52 (@Transfer.Prog.models_empty q47) q53 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q52 i)) (@Transfer.Prog.models_empty q47) q71 :); have q94 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q47 U q54) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q54 (@Transfer.Prog.models_empty q47) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q50 q58 q51 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q52 q59 q53 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q48 q58 q49 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Window U i) _ (fun i => Std.Window (q54 i) (q48 i)) q58 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U (Window U i)) _ (fun i => q54 i × Std.Window (q54 i) (q48 i)) q72 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q86 :); have q92 := (fun (q56 : ShelfModel.Sample → ℕ) (q57 : Rep q47 h q56) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q56 q60 q57 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ i _ q48 q61 q49 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q56 q58 q57 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => Std.Window (q54 i) (q56 i)) q58 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U q33) _ (fun i => q54 i × Std.Window (q54 i) (q56 i)) q72 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Seat k U q33) _ (fun i => Fin (q52 i) × q54 i × Std.Window (q54 i) (q56 i)) q69 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Dice U J k h) _ (fun i => (q50 i × Bool × Bool) × Fin (q52 i) × q54 i × Std.Window (q54 i) (q56 i)) (@Transfer.Prog.models_empty q47) q80 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => Fin (q52 i) × q54 i × Std.Window (q54 i) (q48 i)) q81 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :);
        have q91 := (@Transfer.Prog.fits q47 ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Std.Dice ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 → Fin ρ.1.1.2 × ρ.1.1.1.1.2 × Std.Window ρ.1.1.1.1.2 ρ.2) (fun ρ =>
        Std.select ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) h) i) q90 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q54 i⟩, q50 i⟩, q52 i⟩, q56 i⟩, q48 i⟩) q62 q89 :); (Transfer.doneBase q47 _ q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q47 (Type 1) Type) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q98 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q100 :)
      have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q5 := (Transfer.tr_fact (IsHFinite U) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q123 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q121 := (fun (q8 : ShelfModel.Sample → ℕ)
        (q9 : Rep q6.stage i q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q8 (@Transfer.Prog.models_empty q6.stage) q9 :); have q119 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q6.stage h q10) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q118 := (fun (q15 : Reidx q6.stage)
        (q16 : ∀ (i : ShelfModel.Sample), q8 (q15.run i) ≤ q10 (q15.run i)) => let q17 := (q15.stage :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17)
        (@Transfer.tr_std q17 Type Bool) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q23 (@Transfer.tr_std q17 Type Bool) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q24 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q6.run (q15.run i))) (@Transfer.Prog.models_empty q17) (Rep.reidx (Rep.reidx q3 q6) q15) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => Std.Window (q2 (q6.run (q15.run i))) (q10 (q15.run i))) q32 (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17 _ _ _ _ h _ _ q32
        (@Rep.reidx _ _ _ h q10 q11 q15))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Window U i) _ (fun i => Std.Window (q2 (q6.run
        (q15.run i))) (q8 (q15.run i))) q32 (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17 _ _ _ _ i _ _ q32 (@Rep.reidx _ _ _ i q8 q9 q15))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q41 :); have q116 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 J q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q18 (@Transfer.Prog.models_empty q17) q19 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q18 i × Bool × Bool) (@Transfer.Prog.models_empty q17) q27 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q18 q32 q19 :);
        have q114 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q17 k q20) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q20 (@Transfer.Prog.models_empty q17) q21 :); have q30 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q20 i)) (@Transfer.Prog.models_empty q17) q30 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (ProdObj U q33) _ (fun i => q2 (q6.run (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q10 (q15.run i))) q31 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Seat k U q33) _ (fun i => Fin (q20 i) × q2 (q6.run (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q10 (q15.run i))) q28 q37 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Dice U J k h) _ (fun i => (q18 i × Bool × Bool) × Fin (q20 i) × q2 (q6.run
        (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q10 (q15.run i))) (@Transfer.Prog.models_empty q17) q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U (Window U i)) _ (fun i => q2 (q6.run
        (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q8 (q15.run i))) q31 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _
        (fun i => Fin (q20 i) × q2 (q6.run (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q8 (q15.run i))) q40 q44 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q20 q103 q21 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q10 (q15.run i)) q104 (Rep.reidx q11 q15) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q8 (q15.run i)) q105
        (Rep.reidx q9 q15) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ q106 :); have q108 := (@Transfer.Prog.models_push q17 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q90
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Dice U J k h)) q45) (select i) (fun i => ⟨⟨PUnit.unit, (q18 i × Bool × Bool) × Fin (q20 i) × q2
        (q6.run (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q10 (q15.run i))⟩, Fin (q20 i) × q2 (q6.run (q15.run i)) × Std.Window (q2 (q6.run (q15.run i))) (q8 (q15.run i))⟩) (fun i => Std.select (q8 (q15.run i))) q46 q107 :);
        have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q108 :); have q112 := (fun (q110 : ShelfModel.Sample) => @q0 _ (q7 (q15.run q110)) _ _ (q16 q110) (q18 q110) (q20 q110) :); have q113 := (Transfer.finish
        (Balanced (I := Dice U J k h) (select i)) _ q109 q112 :); (Transfer.doneBase q17 _ q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17
        (Type 1) Type) q116 :) :); (Transfer.dischargeProof _ _ _ l _ q14 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q6.stage Type ℕ) q121 :) :); (Transfer.dischargeProof _ _ _ f _ q5 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q124 :)
      exact Transfer.doneClose _ _ q126); clear U J k h select_balanced f i l; intro U f i h l J k); exact Std.select_balanced l

theorem key_balanced : Balanced (key (U:=U) (J:=J) (k:=k) (h:=h)) := by
  (suffices q0 : ∀ {J : Type} {k : ℕ} {U : Type} {h : ℕ}, Std.Balanced (I := (J × Bool × Bool) × Fin k × U × Std.Window U h) Prod.fst from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q24 := Window U h
      let q31 := Dice U J k h
      have q77 := fun (q34 : ShelfModel.Stage) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q34) (@Transfer.tr_std q34 Type Bool) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q47 (@Transfer.tr_std q34 Type Bool) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q75 := (fun
        (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 J q35) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (ProdObj Bit Bit) _ (fun i => Bool × Bool) q43 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i =>
        q35 i × Bool × Bool) (@Transfer.Prog.models_empty q34) q51 :); have q73 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q34 k q37) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q37 q43 q38 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q37 (@Transfer.Prog.models_empty q34) q38 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q37 i)) (@Transfer.Prog.models_empty q34) q54 :); have q71 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q34 U q39) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ U _ q39 q44 q40 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q39 (@Transfer.Prog.models_empty q34) q40 :); have q69 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q34 h q41) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q41 q45 q42 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q41 q56 q42 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Std.Window (q39 i) (q41 i)) q56 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U q24) _ (fun i => q39 i × Std.Window (q39 i) (q41 i)) q55 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Seat k U q24) _ (fun i => Fin (q37 i) × q39 i × Std.Window (q39 i) (q41 i)) q52 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => (q35 i × Bool × Bool) × Fin (q37 i) × q39 i × Std.Window (q39 i) (q41 i)) (@Transfer.Prog.models_empty q34) q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q35 i × Bool × Bool) q65 q51 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q68 := (@Transfer.Prog.fits q34
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × ℕ) (fun ρ => (ρ.1.1.1.2 × Bool × Bool) × Fin ρ.1.1.2 × ρ.1.2 × Std.Window ρ.1.2 ρ.2 → ρ.1.1.1.2 × Bool × Bool) (fun ρ => Prod.fst) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) k) U) h) (Arr q31 (Key J)) (fun i => ⟨⟨⟨⟨PUnit.unit, q35 i⟩, q37 i⟩, q39 i⟩, q41 i⟩) q46 q67 :); (Transfer.doneBase q34 _ q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q34 Type ℕ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q75 :)
      have q92 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q90 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (ProdObj Bit Bit) _ (fun i => Bool × Bool) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i =>
        q2 i × Bool × Bool) (@Transfer.Prog.models_empty q1) q16 :); have q88 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 k q5) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q5
        (@Transfer.Prog.models_empty q1) q6 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q5 i))
        (@Transfer.Prog.models_empty q1) q19 :); have q86 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 U q7) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q7 (@Transfer.Prog.models_empty q1) q8 :);
        have q84 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 h q9) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q9 q21 q10 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Std.Window (q7 i) (q9 i)) q21 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj U q24) _ (fun i => q7 i × Std.Window (q7 i) (q9 i)) q20 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Seat k U q24) _ (fun i => Fin (q5 i) × q7 i × Std.Window (q7 i) (q9 i)) q17 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => (q2 i × Bool × Bool) × Fin (q5 i) × q7 i × Std.Window (q7 i) (q9 i)) (@Transfer.Prog.models_empty q1) q30 :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (Key J) _ (fun i => q2 i × Bool × Bool) q32 q16 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ (@Transfer.Prog.models_push q1 _ _ _ _ h _ q9
        (@Transfer.Prog.models_push q1 _ _ q4 _ U _ q7 (@Transfer.Prog.models_push q1 _ _ _ _ k _ q5 q11 q6) q8) q10) :); have q79 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q31
        (Key J)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) (Key J)) key (fun i => ⟨⟨PUnit.unit, (q2 i × Bool × Bool) × Fin
        (q5 i) × q7 i × Std.Window (q7 i) (q9 i)⟩, q2 i × Bool × Bool⟩) (fun i => Prod.fst) q33 q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q79 :); have q82 := (fun (q81 : ShelfModel.Sample) => @q0
        (q2 q81) (q5 q81) (q7 q81) (q9 q81) :); have q83 := (Transfer.finish (Balanced (I := q31) key) _ q80 q82 :); (Transfer.doneBase q1 _ q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q90 :)
      exact Transfer.doneClose _ _ q92); clear U J k h key_balanced; intro J k U h); exact OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.fst

abbrev slot (i t : ℕˢ) (w : Tile U (Window U i)) := cell (i+1) t (tile U i w)

set_option maxHeartbeats 4000000 in
theorem kick_left (i t : ℕˢ) (w : Tile U (Window U i)) (d : Dice U J k h) :
    link c g h (std false) (slot i (t+1) w) d = slot i t w := by
  (suffices q0 : ∀ {U J : Type} {k h : ℕ} (c : J → U ≃ U) (g : U → Fin k × (Fin k → (J × Bool × Bool) × Bool)) (i t : ℕ) (w : U × Std.Window U i × Std.Window U i) (d : (J × Bool × Bool) × Fin k × U × Std.Window U h), Std.link c g false
     ⟨i + 1, (t + 1, DFunLike.coe (Equiv.refl (U × Std.Window U i × Std.Window U i)) w)⟩ d = ⟨i + 1, (t, DFunLike.coe (Equiv.refl (U × Std.Window U i × Std.Window U i)) w)⟩ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q28 := ProdObj Bit Bit
      let q43 := Arr U (Ticket k J)
      let q49 := Window U i
      let q55 := ProdObj q49 q49
      let q61 := Tile U q49
      let q76 := Window U h
      let q81 := Seat k U q76
      let q87 := Dice U J k h
      let q88 := Arr q87 (State U)
      let q89 := link c g h (std false)
      let q90 := t + 1
      let q91 := slot i q90 w
      let q92 := ieval q89 q91
      have q197 := fun (q114 : ShelfModel.Stage) => have q195 := (fun (q115 : ShelfModel.Sample → Type) (q116 : Rep q114 J q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q115
        (@Transfer.Prog.models_empty q114) q116 :); have q193 := (fun (q117 : ShelfModel.Sample → Type) (q118 : Rep q114 U q117) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q117
        (@Transfer.Prog.models_empty q114) q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q117 q120 q118 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q121 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q117 i ≃ q117 i) q119 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q192 := (fun (q125 : Reidx q114)
        (q126 : (i : ShelfModel.Sample) → q115 (q125.run i) → q117 (q125.run i) ≃ q117 (q125.run i)) (q127 : Rep q125.stage c q126) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q117 (q125.run i))
        (@Transfer.Prog.models_empty q125.stage) (Rep.reidx q118 q125) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q115 (q125.run i)) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx q116 q125) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q125.stage) (@Transfer.tr_std q125.stage Type Bool) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q135 (@Transfer.tr_std q125.stage Type Bool) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _
        (fun i => Bool × Bool) q134 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q115 (q125.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q125.stage) q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q140 (@Transfer.tr_std q125.stage Type Bool) :); have q142 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q141 :); have q190 := (fun (q128 : ShelfModel.Sample → ℕ) (q129 : Rep q125.stage k q128) => have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q128
        (@Transfer.Prog.models_empty q125.stage) q129 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q128 i))
        (@Transfer.Prog.models_empty q125.stage) q132 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q115 (q125.run i) × Bool × Bool) × Bool) q133 q142 :);
        have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q128 i) → (q115
        (q125.run i) × Bool × Bool) × Bool) q133 q144 :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin
        (q128 i) × (Fin (q128 i) → (q115 (q125.run i) × Bool × Bool) × Bool)) q130 q146 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q147 :); have q189 := (fun (q149 : Reidx q125.stage)
        (q150 : (i : ShelfModel.Sample) → q117 (q125.run (q149.run i)) → Fin (q128 (q149.run i)) × (Fin (q128 (q149.run i)) → (q115 (q125.run (q149.run i)) × Bool × Bool) × Bool)) (q151 : Rep q149.stage g q150) =>
        have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q117 (q125.run (q149.run i))) (@Transfer.Prog.models_empty q149.stage) (Rep.reidx (Rep.reidx q118 q125) q149) :); have q157 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ J _ (fun i => q115 (q125.run (q149.run i))) q156 (Rep.reidx (Rep.reidx q116 q125) q149) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q128 (q149.run i)) q157
        (Rep.reidx q129 q149) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q117 (q125.run (q149.run i)))) (@Transfer.Prog.models_empty q149.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q156) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q115 (q125.run (q149.run i))) (@Transfer.Prog.models_empty q149.stage) (Rep.reidx
        (Rep.reidx q116 q125) q149) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q164 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q149.stage) (@Transfer.tr_std q149.stage Type Bool)) (@Transfer.tr_std q149.stage Type Bool))) :); have q166 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q115 (q125.run (q149.run i)) × Bool × Bool) (@Transfer.Prog.models_empty q149.stage) q166 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q128 (q149.run i)) (@Transfer.Prog.models_empty q149.stage) (Rep.reidx q129 q149) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q128 (q149.run i))) (@Transfer.Prog.models_empty q149.stage) q169 :); have q187 := (fun (q152 : ShelfModel.Sample → Bool)
        (q153 : Rep q149.stage (std false) q152) => have q185 := (fun (q154 : ShelfModel.Sample → ℕ) (q155 : Rep q149.stage h q154) => have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q154 q158 q155 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q126 (q149.run i)) q159 (@Rep.reidx _ _ _ c q126 q127 q149) :); have q161 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q43 _ g _ q150 q160 q151 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ (std false) _ q152 q161 q153 :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q154 q156 q155 :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q76 _ (fun i => Std.Window (q117 (q125.run (q149.run i))) (q154 i)) q156 q172 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (ProdObj U q76) _ (fun i => q117 (q125.run (q149.run i)) × Std.Window (q117 (q125.run (q149.run i))) (q154 i)) q170 q174 :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q175 :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q81 _ (fun i => Fin (q128 (q149.run i)) × q117 (q125.run (q149.run i)) × Std.Window (q117 (q125.run (q149.run i))) (q154 i)) q167 q176 :);
        have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q87 _ (fun i => (q115 (q125.run (q149.run i)) × Bool × Bool) × Fin (q128
        (q149.run i)) × q117 (q125.run (q149.run i)) × Std.Window (q117 (q125.run (q149.run i))) (q154 i)) (@Transfer.Prog.models_empty q149.stage) q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _
        (fun i => Std.State (q117 (q125.run (q149.run i)))) q179 (@Transfer.Prog.rep_readType _ _ _ _ _ q156) :); have q181 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q180 :); have q182 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q88 _ (fun i => (q115 (q125.run (q149.run i)) × Bool × Bool) × Fin (q128 (q149.run i)) × q117 (q125.run (q149.run i)) × Std.Window (q117 (q125.run (q149.run i))) (q154 i) → Std.State (q117 (q125.run
        (q149.run i)))) q163 q181 :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q182 :); have q184 := (@Transfer.Prog.fits q149.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) × Bool) (fun ρ =>
        Std.State ρ.1.1.1.1.1.1.2 → Std.Dice ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 → Std.State ρ.1.1.1.1.1.1.2) (fun ρ => Std.link ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) (fun ρ => Bool) Bit (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q43 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) h) c) g) (std false)) (Op
        (State U) q87) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q117 (q125.run (q149.run i))⟩, q115 (q125.run (q149.run i))⟩, q128 (q149.run i)⟩, q154 i⟩, q126 (q149.run i)⟩, q150 i⟩, q152 i⟩) q162 q183 :); (Transfer.doneBase q149.stage _ q184 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q149.stage Type ℕ) q185 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q149.stage Type Bool) q187 :) :); (Transfer.discharge _ _ q43 _ _ q148 q189 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125.stage Type ℕ) q190 :) :); (Transfer.discharge _ _ (Net U J) _ _ q124 q192 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 (Type 1) Type) q193 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 (Type 1) Type) q195 :)
      let q214 := i + 1
      let q225 := Window U q214
      let q226 := HEquiv.eval (tile U i) w
      have q240 := fun (q211 : ShelfModel.Stage) => have q238 := (fun (q212 : ShelfModel.Sample → ℕ) (q213 : Rep q211 q214 q212) => have q236 := (fun (q215 : ShelfModel.Sample → ℕ) (q216 : Rep q211 q90 q215) => have q234 := (fun
        (q217 : ShelfModel.Sample → Type) (q218 : Rep q211 U q217) => have q219 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q217 (@Transfer.Prog.models_empty q211) q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q214 _ q212 q219 q213 :); have q221 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q220 :); have q233 := (fun (q222 : Reidx q211) (q223 : (i : ShelfModel.Sample) → Std.Window (q217 (q222.run i))
        (q212 (q222.run i))) (q224 : Rep q222.stage q226 q223) => have q227 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q217 (q222.run i)) (@Transfer.Prog.models_empty q222.stage) (Rep.reidx q218 q222) :);
        have q228 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q214 _ (fun i => q212 (q222.run i)) q227 (Rep.reidx q213 q222) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q90 _ (fun i => q215
        (q222.run i)) q228 (Rep.reidx q216 q222) :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q225 _ q226 _ q223 q229 q224 :); have q231 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.State ρ.2) _ _ q227 :); have q232 := (@Transfer.Prog.fits q222.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ =>
        ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q225 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q214) q90) q226) (State U) (fun i => ⟨⟨⟨⟨PUnit.unit, q217 (q222.run i)⟩, q212 (q222.run i)⟩, q215
        (q222.run i)⟩, q223 i⟩) q230 q231 :); (Transfer.doneBase q222.stage _ q232 :) :); (Transfer.discharge _ _ q225 _ _ q221 q233 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 (Type 1) Type) q234 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 Type ℕ) q236 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 Type ℕ) q238 :)
      let q276 := HEquiv q61 q225
      have q282 := fun (q258 : ShelfModel.Stage) => have q280 := (fun (q259 : ShelfModel.Sample → Type) (q260 : Rep q258 U q259) => have q263 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q259
        (@Transfer.Prog.models_empty q258) q260 :); have q278 := (fun (q261 : ShelfModel.Sample → ℕ) (q262 : Rep q258 i q261) => have q264 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q261 q263 q262 :);
        have q265 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q264 :); have q266 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => Std.Window (q259 i) (q261 i))
        (@Transfer.Prog.models_empty q258) q265 :); have q267 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => Std.Window (q259 i) (q261 i)) q266 q265 :); have q268 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => Std.Window (q259 i) (q261 i) × Std.Window (q259 i) (q261 i)) q263 q268 :); have q270 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q269 :); have q271 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q61 _ (fun i => q259 i × Std.Window (q259 i) (q261 i) × Std.Window (q259 i) (q261 i)) (@Transfer.Prog.models_empty q258) q270 :);
        have q272 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q214 _ (fun i => q261 i + 1) q263 (@Transfer.Prog.rep_read q258 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ (@Transfer.Prog.models_push q258 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q258 (PUnit.{1}) _ _ _ i _ q261 (@Transfer.Prog.models_empty q258) q262) (@Transfer.tr_std q258 ℕ _))) :); have q273 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q272 :);
        have q274 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q225 _ (fun i => Std.Window (q259 i) (q261 i + 1)) q271 q273 :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q274 :);
        have q277 := (@Transfer.Prog.fits q258 ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2 ≃ ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2) (fun ρ => Equiv.refl
        (ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) i) q276 (fun i =>
        ⟨⟨PUnit.unit, q259 i⟩, q261 i⟩) q264 q275 :); (Transfer.doneBase q258 _ q277 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q258 Type ℕ) q278 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q258 (Type 1) Type) q280 :)
      have q320 := fun (q294 : ShelfModel.Stage) => have q318 := (fun (q295 : ShelfModel.Sample → ℕ) (q296 : Rep q294 q214 q295) => have q316 := (fun (q297 : ShelfModel.Sample → ℕ) (q298 : Rep q294 t q297) => have q314 := (fun
        (q299 : ShelfModel.Sample → Type) (q300 : Rep q294 U q299) => have q301 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q299 (@Transfer.Prog.models_empty q294) q300 :); have q302 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q214 _ q295 q301 q296 :); have q303 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q302 :); have q313 := (fun (q304 : Reidx q294) (q305 : (i : ShelfModel.Sample) → Std.Window (q299 (q304.run i))
        (q295 (q304.run i))) (q306 : Rep q304.stage q226 q305) => have q307 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q299 (q304.run i)) (@Transfer.Prog.models_empty q304.stage) (Rep.reidx q300 q304) :);
        have q308 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q214 _ (fun i => q295 (q304.run i)) q307 (Rep.reidx q296 q304) :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q297
        (q304.run i)) q308 (Rep.reidx q298 q304) :); have q310 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q225 _ q226 _ q305 q309 q306 :); have q311 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.State ρ.2) _ _ q307 :); have q312 := (@Transfer.Prog.fits q304.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ =>
        ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q225 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q214) t) q226) (State U) (fun i => ⟨⟨⟨⟨PUnit.unit, q299 (q304.run i)⟩, q295 (q304.run i)⟩, q297
        (q304.run i)⟩, q305 i⟩) q310 q311 :); (Transfer.doneBase q304.stage _ q312 :) :); (Transfer.discharge _ _ q225 _ _ q303 q313 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q294 (Type 1) Type) q314 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q294 Type ℕ) q316 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q294 Type ℕ) q318 :)
      have q345 := fun (q1 : ShelfModel.Stage) => have q343 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q341 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2 i ≃ q2 i) q11 q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q339 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 k q7) => have q337 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 h q9) =>
        have q336 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q5 (q17.run i) → q2 (q17.run i) ≃ q2 (q17.run i)) (q19 : Rep q17.stage c q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2
        (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q8 q17) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q6 q17) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q25 (@Transfer.tr_std q17.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _
        (fun i => Bool × Bool) q24 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q5 (q17.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q17.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q17.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q5 (q17.run i) × Bool × Bool) × Bool) q23 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q7 (q17.run i)) → (q5 (q17.run i) × Bool × Bool) × Bool) q23 q35 :); have q37 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin (q7 (q17.run i)) × (Fin (q7 (q17.run i)) → (q5 (q17.run i) × Bool × Bool) × Bool)) q20 q37 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q335 := (fun (q40 : Reidx q17.stage) (q41 : (i : ShelfModel.Sample) → q2 (q17.run (q40.run i)) → Fin (q7 (q17.run (q40.run i))) × (Fin (q7 (q17.run
        (q40.run i))) → (q5 (q17.run (q40.run i)) × Bool × Bool) × Bool)) (q42 : Rep q40.stage g q41) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q40.run i)))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q3 q17) q40) :); have q333 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q40.stage i q44) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ i _ q44 q48 q45 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => Std.Window (q2 (q17.run
        (q40.run i))) (q44 i)) (@Transfer.Prog.models_empty q40.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => Std.Window (q2 (q17.run (q40.run i))) (q44 i)) q52 q51 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q55 _ (fun i => Std.Window (q2 (q17.run (q40.run i))) (q44 i) × Std.Window (q2 (q17.run
        (q40.run i))) (q44 i)) q48 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q331 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q40.stage t q46) => have q330 := (fun (q58 : Reidx q40.stage)
        (q59 : (i : ShelfModel.Sample) → q2 (q17.run (q40.run (q58.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run i)))) (q44 (q58.run i)) × Std.Window (q2 (q17.run (q40.run (q58.run i)))) (q44 (q58.run i)))
        (q60 : Rep q58.stage w q59) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q40.run (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q17) q40) q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage Type Bool) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q63 (@Transfer.tr_std q58.stage Type Bool) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q62 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q40.run (q58.run i))) × Bool × Bool) (@Transfer.Prog.models_empty q58.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run (q40.run
        (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q40) q58) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7 (q17.run (q40.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q40.run
        (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q40) q58) :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q40) q58 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ h _ (fun i => q9 (q17.run (q40.run (q58.run i)))) q72 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q76 _
        (fun i => Std.Window (q2 (q17.run (q40.run (q58.run i)))) (q9 (q17.run (q40.run (q58.run i))))) q72 q75 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (ProdObj U q76) _ (fun i => q2 (q17.run (q40.run (q58.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run i)))) (q9 (q17.run (q40.run (q58.run i))))) q71 q78 :); have q80 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q81 _ (fun i => Fin (q7 (q17.run (q40.run (q58.run i)))) × q2 (q17.run (q40.run (q58.run i))) × Std.Window (q2 (q17.run (q40.run
        (q58.run i)))) (q9 (q17.run (q40.run (q58.run i))))) q68 q80 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :); have q329 := (fun (q84 : Reidx q58.stage) (q85 : (i : ShelfModel.Sample) → (q5 (q17.run
        (q40.run (q58.run (q84.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run
        (q58.run (q84.run i)))))) (q86 : Rep q84.stage d q85) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q84.stage) (@Transfer.tr_std q84.stage Type Bool) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q93 (@Transfer.tr_std q84.stage Type Bool) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q94 :); have q96 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q40) q58) q84 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q40.run (q58.run (q84.run i))))) (@Transfer.Prog.models_empty q84.stage) q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q97 q95 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q40.run (q58.run (q84.run i)))) × Bool × Bool) (@Transfer.Prog.models_empty q84.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7
        (q17.run (q40.run (q58.run (q84.run i)))))) (@Transfer.Prog.models_empty q84.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q84.stage)
        (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q40) q58) q84))) :); have q102 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q40) q58) q84 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ U _ (fun i => q2 (q17.run (q40.run (q58.run (q84.run i))))) (@Transfer.Prog.models_empty q84.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q17.run (q40.run (q58.run
        (q84.run i))))) q103 (Rep.reidx q73 q84) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q76 _ (fun i => Std.Window (q2
        (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i)))))) q103 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (ProdObj U q76) _ (fun i => q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i)))))) q101 q107 :);
        have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q81 _ (fun i => Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run
        (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i)))))) q100 q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q87 _ (fun i => (q5 (q17.run (q40.run (q58.run (q84.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run (q58.run
        (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i)))))) (@Transfer.Prog.models_empty q84.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (State U) _ (fun i => Std.State (q2 (q17.run (q40.run (q58.run (q84.run i)))))) q112 (@Transfer.Prog.rep_readType _ _ _ _ _ q103) :); have q198 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q40) q58) q84 :);
        have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q40.run (q58.run (q84.run i))))) q103 q96 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run
        (q40.run (q58.run (q84.run i))))) q199 q198 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q17.run (q40.run (q58.run (q84.run i))))) q200 (Rep.reidx q73 q84) :); have q202 := (Rep.reidx
        (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q18 q19 q40) q58) q84 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q18 (q40.run (q58.run (q84.run i)))) q201 q202 :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q43 _ g _ (fun i => q41 (q58.run (q84.run i))) q203 (@Rep.reidx _ q43 _ g _
        (@Rep.reidx _ q43 _ g q41 q42 q58) q84) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ (std false) _ (fun i => false) q204 (@Transfer.tr_std q84.stage Bool false) :);
        have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q197) _ q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q2 (q17.run (q40.run (q58.run (q84.run i))))))
        (@Transfer.Prog.models_empty q84.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q103) :); have q208 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :); have q209 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q88 _ (fun i => (q5 (q17.run (q40.run (q58.run (q84.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run
        (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i))))) → Std.State (q2 (q17.run (q40.run (q58.run (q84.run i)))))) q207 q208 :); have q210 := (@Transfer.Prog.models_push q84.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) q88) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q88) q89 (fun i => ⟨⟨PUnit.unit, Std.State
        (q2 (q17.run (q40.run (q58.run (q84.run i)))))⟩, (q5 (q17.run (q40.run (q58.run (q84.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2
        (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i))))) → Std.State (q2 (q17.run (q40.run (q58.run (q84.run i)))))⟩) (fun i => Std.link (q18 (q40.run (q58.run (q84.run i)))) (q41 (q58.run
        (q84.run i))) false) q209 q206 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q44 (q58.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q45 q58) q84) :);
        have q242 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q241 (@Transfer.tr_std q84.stage ℕ 1) :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q242 :);
        have q244 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q214 _ (fun i => q44 (q58.run (q84.run i)) + 1) q103 q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q46 (q58.run
        (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q47 q58) q84) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q245 (@Transfer.tr_std q84.stage ℕ 1) :);
        have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q246 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q90 _ (fun i => q46 (q58.run (q84.run i)) + 1) q244 q247 :);
        have q249 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i => Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i)))) (@Transfer.Prog.models_empty q84.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q103 (Rep.reidx (Rep.reidx q45 q58) q84))) :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q44 (q58.run
        (q84.run i))) q103 (Rep.reidx (Rep.reidx q45 q58) q84) :); have q251 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q250 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q49 _ (fun i =>
        Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i)))) q249 q251 :); have q253 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q55 _ (fun i => Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i)))) q103 q253 :);
        have q255 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q254 :); have q256 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q61 _ (fun i => q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run
        (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i)))) (@Transfer.Prog.models_empty q84.stage) q255 :);
        have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q225 _ (fun i => Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i)) + 1)) q256 (@Transfer.Prog.rep_readType _ _ _ _ _ q244) :);
        have q283 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q282) _ q250 :); have q284 := (@Transfer.Prog.models_push q84.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q276 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q61) q225) (tile U i) (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run
        (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i)))⟩, Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run
        (q84.run i)) + 1)⟩) (fun i => Equiv.refl (q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run
        (q84.run i))))) (q44 (q58.run (q84.run i))))) q257 q283 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q61 _ w _ (fun i => q59 (q84.run i)) q284 (@Rep.reidx _ q61 _ w q59 q60 q84) :);
        have q286 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q61 q225 (tile U i) w) _ q285 :); have q287 := (@Transfer.Prog.models_push q84.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
        Std.Window ρ.1.1.2 ρ.1.2) q225 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty U) q214) q90) q226 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q40.run (q58.run (q84.run i))))⟩, q44 (q58.run (q84.run i)) + 1⟩, q46 (q58.run (q84.run i)) + 1⟩) (fun i => DFunLike.coe (Equiv.refl (q2 (q17.run
        (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))))) (q59
        (q84.run i))) q248 q286 :); have q288 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q240) _ q287 :); have q289 := (@Transfer.Prog.models_push q84.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
        (fun ρ => ρ.1.1.2) (State U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) q88) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q88) q89) q91 (fun i => ⟨⟨⟨PUnit.unit, Std.State (q2 (q17.run (q40.run (q58.run (q84.run i)))))⟩, (q5 (q17.run (q40.run (q58.run
        (q84.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q9 (q17.run (q40.run (q58.run
        (q84.run i))))) → Std.State (q2 (q17.run (q40.run (q58.run (q84.run i)))))⟩, Std.link (q18 (q40.run (q58.run (q84.run i)))) (q41 (q58.run (q84.run i))) false⟩) (fun i => ⟨q44 (q58.run (q84.run i)) + 1, (q46 (q58.run
        (q84.run i)) + 1, DFunLike.coe (Equiv.refl (q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2 (q17.run (q40.run (q58.run
        (q84.run i))))) (q44 (q58.run (q84.run i))))) (q59 (q84.run i)))⟩) q210 q288 :); have q290 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (State U) q88 q89 q91) _ q289 :); have q291 := (@Transfer.Prog.models_push q84.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q88 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q87) (State U)) q92 (fun i =>
        ⟨⟨PUnit.unit, (q5 (q17.run (q40.run (q58.run (q84.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q58.run (q84.run i))))) × q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run
        (q84.run i))))) (q9 (q17.run (q40.run (q58.run (q84.run i)))))⟩, Std.State (q2 (q17.run (q40.run (q58.run (q84.run i)))))⟩) (fun i => Std.link (q18 (q40.run (q58.run (q84.run i)))) (q41 (q58.run (q84.run i))) false ⟨q44 (q58.run
        (q84.run i)) + 1, (q46 (q58.run (q84.run i)) + 1, DFunLike.coe (Equiv.refl (q2 (q17.run (q40.run (q58.run (q84.run i)))) × Std.Window (q2 (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))) × Std.Window (q2
        (q17.run (q40.run (q58.run (q84.run i))))) (q44 (q58.run (q84.run i))))) (q59 (q84.run i)))⟩) q113 q290 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q87 _ d _ q85 q291 q86 :);
        have q293 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q87 (State U) q92 d) _ q292 :); have q321 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q320) _ (@Transfer.Prog.models_push _ _ _ q225 _ q226 _ _
        (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q244 (Rep.reidx (Rep.reidx q47 q58) q84)) q286) :); have q322 := (Transfer.tr_eq _ _ (ieval q92 d) (slot i t w) _ _ q293 q321 :); have q327 := (fun (q323 : ShelfModel.Sample) =>
        let q324 := (q58.run (q84.run q323) :); let q325 := (q17.run (q40.run q324) :); (@q0 (q2 q325) (q5 q325) (q7 q325) (q9 q325) (q18 (q40.run q324)) (q41 q324) (q44 q324) (q46 q324) (q59 (q84.run q323)) (q85 q323) :) :);
        (Transfer.doneBase q84.stage _ (Transfer.finish _ _ q322 q327) :) :); (Transfer.discharge _ _ q87 _ _ q83 q329 :) :); (Transfer.discharge _ _ q61 _ _ q57 q330 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q40.stage Type ℕ) q331 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage Type ℕ) q333 :) :); (Transfer.discharge _ _ q43 _ _ q39 q335 :) :); (Transfer.discharge _ _ (Net U J) _ _ q16 q336 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q337 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q339 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q341 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q343 :)
      exact Transfer.doneClose _ _ q345); clear U J k h c g kick_left i t w d; intro U J k h c g i t w d); rfl

set_option maxHeartbeats 4000000 in
theorem kick_right (i t : ℕˢ) (w : Tile U (Window U i)) (d : Dice U J k h) :
    link c g h (std true) (slot i (t+1) w) d = slot i t (move (net c g i) c (key d) w) := by
  (suffices q0 : ∀ {U J : Type} {k h : ℕ} (c : J → U ≃ U) (g : U → Fin k × (Fin k → (J × Bool × Bool) × Bool)) (i t : ℕ) (w : U × Std.Window U i × Std.Window U i) (d : (J × Bool × Bool) × Fin k × U × Std.Window U h), Std.link c g true
     ⟨i + 1, (t + 1, DFunLike.coe (Equiv.refl (U × Std.Window U i × Std.Window U i)) w)⟩ d = ⟨i + 1, (t, DFunLike.coe (Equiv.refl (U × Std.Window U i × Std.Window U i)) (DFunLike.coe (Std.move (Std.net c g i) c d.1) w))⟩ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q20 := Net U J
      let q29 := ProdObj Bit Bit
      let q44 := Arr U (Ticket k J)
      let q50 := Window U i
      let q56 := ProdObj q50 q50
      let q62 := Tile U q50
      let q77 := Window U h
      let q80 := ProdObj U q77
      let q83 := Seat k U q77
      let q89 := Dice U J k h
      let q90 := Arr q89 (State U)
      let q91 := link c g h (std true)
      let q92 := t + 1
      let q93 := slot i q92 w
      let q94 := ieval q91 q93
      have q199 := fun (q116 : ShelfModel.Stage) => have q197 := (fun (q117 : ShelfModel.Sample → Type) (q118 : Rep q116 J q117) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q117
        (@Transfer.Prog.models_empty q116) q118 :); have q195 := (fun (q119 : ShelfModel.Sample → Type) (q120 : Rep q116 U q119) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q119
        (@Transfer.Prog.models_empty q116) q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q119 q122 q120 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q123 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q119 i ≃ q119 i) q121 q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q194 := (fun (q127 : Reidx q116)
        (q128 : (i : ShelfModel.Sample) → q117 (q127.run i) → q119 (q127.run i) ≃ q119 (q127.run i)) (q129 : Rep q127.stage c q128) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q119 (q127.run i))
        (@Transfer.Prog.models_empty q127.stage) (Rep.reidx q120 q127) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q117 (q127.run i)) (@Transfer.Prog.models_empty q127.stage) (Rep.reidx q118 q127) :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q127.stage) (@Transfer.tr_std q127.stage Type Bool) :); have q138 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q137 (@Transfer.tr_std q127.stage Type Bool) :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _
        (fun i => Bool × Bool) q136 q139 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q117 (q127.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q127.stage) q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q142 (@Transfer.tr_std q127.stage Type Bool) :); have q144 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q143 :); have q192 := (fun (q130 : ShelfModel.Sample → ℕ) (q131 : Rep q127.stage k q130) => have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q130
        (@Transfer.Prog.models_empty q127.stage) q131 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q130 i))
        (@Transfer.Prog.models_empty q127.stage) q134 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q117 (q127.run i) × Bool × Bool) × Bool) q135 q144 :);
        have q146 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q130 i) → (q117
        (q127.run i) × Bool × Bool) × Bool) q135 q146 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin
        (q130 i) × (Fin (q130 i) → (q117 (q127.run i) × Bool × Bool) × Bool)) q132 q148 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q191 := (fun (q151 : Reidx q127.stage)
        (q152 : (i : ShelfModel.Sample) → q119 (q127.run (q151.run i)) → Fin (q130 (q151.run i)) × (Fin (q130 (q151.run i)) → (q117 (q127.run (q151.run i)) × Bool × Bool) × Bool)) (q153 : Rep q151.stage g q152) =>
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q119 (q127.run (q151.run i))) (@Transfer.Prog.models_empty q151.stage) (Rep.reidx (Rep.reidx q120 q127) q151) :); have q159 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ J _ (fun i => q117 (q127.run (q151.run i))) q158 (Rep.reidx (Rep.reidx q118 q127) q151) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q130 (q151.run i)) q159
        (Rep.reidx q131 q151) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q119 (q127.run (q151.run i)))) (@Transfer.Prog.models_empty q151.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q158) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q117 (q127.run (q151.run i))) (@Transfer.Prog.models_empty q151.stage) (Rep.reidx
        (Rep.reidx q118 q127) q151) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Bool × Bool) q166 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q151.stage) (@Transfer.tr_std q151.stage Type Bool)) (@Transfer.tr_std q151.stage Type Bool))) :); have q168 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q117 (q127.run (q151.run i)) × Bool × Bool) (@Transfer.Prog.models_empty q151.stage) q168 :);
        have q170 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q130 (q151.run i)) (@Transfer.Prog.models_empty q151.stage) (Rep.reidx q131 q151) :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q130 (q151.run i))) (@Transfer.Prog.models_empty q151.stage) q171 :); have q189 := (fun (q154 : ShelfModel.Sample → Bool)
        (q155 : Rep q151.stage (std true) q154) => have q187 := (fun (q156 : ShelfModel.Sample → ℕ) (q157 : Rep q151.stage h q156) => have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q156 q160 q157 :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q20 _ c _ (fun i => q128 (q151.run i)) q161 (@Rep.reidx _ q20 _ c q128 q129 q151) :); have q163 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ q152 q162 q153 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ (std true) _ q154 q163 q155 :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q156 q158 q157 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q77 _ (fun i => Std.Window (q119 (q127.run (q151.run i))) (q156 i)) q158 q174 :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q80 _ (fun i => q119 (q127.run (q151.run i)) × Std.Window (q119 (q127.run (q151.run i))) (q156 i)) q172 q176 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q177 :);
        have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q83 _ (fun i => Fin (q130 (q151.run i)) × q119 (q127.run (q151.run i)) × Std.Window (q119 (q127.run (q151.run i))) (q156 i)) q169 q178 :);
        have q180 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q89 _ (fun i => (q117 (q127.run (q151.run i)) × Bool × Bool) × Fin (q130
        (q151.run i)) × q119 (q127.run (q151.run i)) × Std.Window (q119 (q127.run (q151.run i))) (q156 i)) (@Transfer.Prog.models_empty q151.stage) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _
        (fun i => Std.State (q119 (q127.run (q151.run i)))) q181 (@Transfer.Prog.rep_readType _ _ _ _ _ q158) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q182 :); have q184 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q90 _ (fun i => (q117 (q127.run (q151.run i)) × Bool × Bool) × Fin (q130 (q151.run i)) × q119 (q127.run (q151.run i)) × Std.Window (q119 (q127.run (q151.run i))) (q156 i) → Std.State (q119 (q127.run
        (q151.run i)))) q165 q183 :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q184 :); have q186 := (@Transfer.Prog.fits q151.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) × Bool) (fun ρ =>
        Std.State ρ.1.1.1.1.1.1.2 → Std.Dice ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 → Std.State ρ.1.1.1.1.1.1.2) (fun ρ => Std.link ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) (fun ρ => Bool) Bit (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q44 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) h) c) g) (std true)) (Op
        (State U) q89) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q119 (q127.run (q151.run i))⟩, q117 (q127.run (q151.run i))⟩, q130 (q151.run i)⟩, q156 i⟩, q128 (q151.run i)⟩, q152 i⟩, q154 i⟩) q164 q185 :); (Transfer.doneBase q151.stage _ q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151.stage Type ℕ) q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151.stage Type Bool) q189 :) :); (Transfer.discharge _ _ q44 _ _ q150 q191 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127.stage Type ℕ) q192 :) :); (Transfer.discharge _ _ q20 _ _ q126 q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 1) Type) q195 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 1) Type) q197 :)
      let q216 := i + 1
      let q227 := Window U q216
      let q228 := tile U i
      have q242 := fun (q213 : ShelfModel.Stage) => have q240 := (fun (q214 : ShelfModel.Sample → ℕ) (q215 : Rep q213 q216 q214) => have q238 := (fun (q217 : ShelfModel.Sample → ℕ) (q218 : Rep q213 q92 q217) => have q236 := (fun
        (q219 : ShelfModel.Sample → Type) (q220 : Rep q213 U q219) => have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q219 (@Transfer.Prog.models_empty q213) q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q216 _ q214 q221 q215 :); have q223 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q222 :); have q235 := (fun (q224 : Reidx q213) (q225 : (i : ShelfModel.Sample) → Std.Window (q219 (q224.run i))
        (q214 (q224.run i))) (q226 : Rep q224.stage (HEquiv.eval q228 w) q225) => have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q219 (q224.run i)) (@Transfer.Prog.models_empty q224.stage)
        (Rep.reidx q220 q224) :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q216 _ (fun i => q214 (q224.run i)) q229 (Rep.reidx q215 q224) :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q92 _
        (fun i => q217 (q224.run i)) q230 (Rep.reidx q218 q224) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q227 _ (HEquiv.eval q228 w) _ q225 q231 q226 :); have q233 := (Transfer.Prog.rep_readType _
        (fun ρ => Std.State ρ.2) _ _ q229 :); have q234 := (@Transfer.Prog.fits q224.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ =>
        ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q227 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q216) q92) (HEquiv.eval q228 w)) (State U) (fun i => ⟨⟨⟨⟨PUnit.unit, q219 (q224.run i)⟩, q214
        (q224.run i)⟩, q217 (q224.run i)⟩, q225 i⟩) q232 q233 :); (Transfer.doneBase q224.stage _ q234 :) :); (Transfer.discharge _ _ q227 _ _ q223 q235 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q213
        (Type 1) Type) q236 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q213 Type ℕ) q238 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q213 Type ℕ) q240 :)
      let q278 := HEquiv q62 q227
      have q284 := fun (q260 : ShelfModel.Stage) => have q282 := (fun (q261 : ShelfModel.Sample → Type) (q262 : Rep q260 U q261) => have q265 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q261
        (@Transfer.Prog.models_empty q260) q262 :); have q280 := (fun (q263 : ShelfModel.Sample → ℕ) (q264 : Rep q260 i q263) => have q266 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q263 q265 q264 :);
        have q267 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q266 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q261 i) (q263 i))
        (@Transfer.Prog.models_empty q260) q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q261 i) (q263 i)) q268 q267 :); have q270 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q269 :); have q271 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => Std.Window (q261 i) (q263 i) × Std.Window (q261 i) (q263 i)) q265 q270 :); have q272 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q271 :); have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q62 _ (fun i => q261 i × Std.Window (q261 i) (q263 i) × Std.Window (q261 i) (q263 i)) (@Transfer.Prog.models_empty q260) q272 :);
        have q274 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q216 _ (fun i => q263 i + 1) q265 (@Transfer.Prog.rep_read q260 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ (@Transfer.Prog.models_push q260 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q260 (PUnit.{1}) _ _ _ i _ q263 (@Transfer.Prog.models_empty q260) q264) (@Transfer.tr_std q260 ℕ _))) :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q274 :);
        have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q227 _ (fun i => Std.Window (q261 i) (q263 i + 1)) q273 q275 :); have q277 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q276 :);
        have q279 := (@Transfer.Prog.fits q260 ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2 ≃ ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2) (fun ρ => Equiv.refl
        (ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) i) q278 (fun i =>
        ⟨⟨PUnit.unit, q261 i⟩, q263 i⟩) q266 q277 :); (Transfer.doneBase q260 _ q279 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q260 Type ℕ) q280 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q260 (Type 1) Type) q282 :)
      let q309 := ieval (move (net c g i) c) (ieval key d)
      let q310 := HEquiv.eval q309 w
      let q311 := HEquiv.eval q228 q310
      have q325 := fun (q296 : ShelfModel.Stage) => have q323 := (fun (q297 : ShelfModel.Sample → ℕ) (q298 : Rep q296 q216 q297) => have q321 := (fun (q299 : ShelfModel.Sample → ℕ) (q300 : Rep q296 t q299) => have q319 := (fun
        (q301 : ShelfModel.Sample → Type) (q302 : Rep q296 U q301) => have q303 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q301 (@Transfer.Prog.models_empty q296) q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q216 _ q297 q303 q298 :); have q305 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q304 :); have q318 := (fun (q306 : Reidx q296) (q307 : (i : ShelfModel.Sample) → Std.Window (q301 (q306.run i))
        (q297 (q306.run i))) (q308 : Rep q306.stage q311 q307) => have q312 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q301 (q306.run i)) (@Transfer.Prog.models_empty q306.stage) (Rep.reidx q302 q306) :);
        have q313 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q216 _ (fun i => q297 (q306.run i)) q312 (Rep.reidx q298 q306) :); have q314 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q299
        (q306.run i)) q313 (Rep.reidx q300 q306) :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q227 _ q311 _ q307 q314 q308 :); have q316 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.State ρ.2) _ _ q312 :); have q317 := (@Transfer.Prog.fits q306.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ =>
        ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q227 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q216) t) q311) (State U) (fun i => ⟨⟨⟨⟨PUnit.unit, q301 (q306.run i)⟩, q297 (q306.run i)⟩, q299
        (q306.run i)⟩, q307 i⟩) q315 q316 :); (Transfer.doneBase q306.stage _ q317 :) :); (Transfer.discharge _ _ q227 _ _ q305 q318 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q296 (Type 1) Type) q319 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q296 Type ℕ) q321 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q296 Type ℕ) q323 :)
      have q326 := @ieval._proof_1 (Key J) (HPerm q62) (move (net c g i) c) (ieval key d)
      have q391 := fun (q327 : ShelfModel.Stage) => have q389 := (fun (q328 : ShelfModel.Sample → Type) (q329 : Rep q327 J q328) => have q332 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q328
        (@Transfer.Prog.models_empty q327) q329 :); have q387 := (fun (q330 : ShelfModel.Sample → Type) (q331 : Rep q327 U q330) => have q333 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q330
        (@Transfer.Prog.models_empty q327) q331 :); have q334 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q330 q333 q331 :); have q335 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q334 :);
        have q336 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q330 i ≃ q330 i) q332 q335 :); have q337 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q336 :); have q386 := (fun (q338 : Reidx q327)
        (q339 : (i : ShelfModel.Sample) → q328 (q338.run i) → q330 (q338.run i) ≃ q330 (q338.run i)) (q340 : Rep q338.stage c q339) => have q343 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q330 (q338.run i))
        (@Transfer.Prog.models_empty q338.stage) (Rep.reidx q331 q338) :); have q347 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q328 (q338.run i)) (@Transfer.Prog.models_empty q338.stage) (Rep.reidx q329 q338) :);
        have q348 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q338.stage) (@Transfer.tr_std q338.stage Type Bool) :); have q349 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q348 (@Transfer.tr_std q338.stage Type Bool) :); have q350 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q349 :); have q351 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _
        (fun i => Bool × Bool) q347 q350 :); have q352 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q351 :); have q353 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q328 (q338.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q338.stage) q352 :); have q354 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q353 (@Transfer.tr_std q338.stage Type Bool) :); have q355 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q354 :); have q384 := (fun (q341 : ShelfModel.Sample → ℕ) (q342 : Rep q338.stage k q341) => have q344 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q341
        (@Transfer.Prog.models_empty q338.stage) q342 :); have q345 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q344 :); have q346 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q341 i))
        (@Transfer.Prog.models_empty q338.stage) q345 :); have q356 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q328 (q338.run i) × Bool × Bool) × Bool) q346 q355 :);
        have q357 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q356 :); have q358 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q341 i) → (q328
        (q338.run i) × Bool × Bool) × Bool) q346 q357 :); have q359 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q358 :); have q360 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin
        (q341 i) × (Fin (q341 i) → (q328 (q338.run i) × Bool × Bool) × Bool)) q343 q359 :); have q361 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q360 :); have q383 := (fun (q362 : Reidx q338.stage)
        (q363 : (i : ShelfModel.Sample) → q330 (q338.run (q362.run i)) → Fin (q341 (q362.run i)) × (Fin (q341 (q362.run i)) → (q328 (q338.run (q362.run i)) × Bool × Bool) × Bool)) (q364 : Rep q362.stage g q363) =>
        have q367 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q330 (q338.run (q362.run i))) (@Transfer.Prog.models_empty q362.stage) (Rep.reidx (Rep.reidx q331 q338) q362) :); have q368 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ J _ (fun i => q328 (q338.run (q362.run i))) q367 (Rep.reidx (Rep.reidx q329 q338) q362) :); have q369 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q341 (q362.run i)) q368
        (Rep.reidx q342 q362) :); have q370 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 _ c _ (fun i => q339 (q362.run i)) q369 (@Rep.reidx _ q20 _ c q339 q340 q362) :); have q371 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ q363 q370 q364 :); have q381 := (fun (q365 : ShelfModel.Sample → ℕ) (q366 : Rep q362.stage i q365) =>
        have q372 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q365 q371 q366 :); have q373 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q365 q367 q366 :); have q374 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q373 :); have q375 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q330 (q338.run (q362.run i))) (q365 i)) (@Transfer.Prog.models_empty q362.stage) q374 :);
        have q376 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q330 (q338.run (q362.run i))) (q365 i)) q375 q374 :); have q377 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q376 :);
        have q378 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q50) _ (fun i => Std.Window (q330 (q338.run (q362.run i))) (q365 i) ≃ Std.Window (q330 (q338.run (q362.run i))) (q365 i)) q367 q377 :);
        have q379 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q378 :); have q380 := (@Transfer.Prog.fits q362.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) × ℕ) (fun ρ => ρ.1.1.1.1.1.2 → Equiv.Perm
        (Std.Window ρ.1.1.1.1.1.2 ρ.2)) (fun ρ => Std.net ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) c) g) i) (Net q50 U) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q330 (q338.run (q362.run i))⟩, q328 (q338.run (q362.run i))⟩, q341 (q362.run i)⟩, q339
        (q362.run i)⟩, q363 i⟩, q365 i⟩) q372 q379 :); (Transfer.doneBase q362.stage _ q380 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q362.stage Type ℕ) q381 :) :); (Transfer.discharge _ _ q44 _ _ q361 q383 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q338.stage Type ℕ) q384 :) :); (Transfer.discharge _ _ q20 _ _ q337 q386 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q327 (Type 1) Type) q387 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q327 (Type 1) Type) q389 :)
      have q448 := fun (q405 : ShelfModel.Stage) => have q418 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q405) (@Transfer.tr_std q405 Type Bool) :);
        have q419 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q418 (@Transfer.tr_std q405 Type Bool) :); have q420 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q419 :); have q446 := (fun
        (q406 : ShelfModel.Sample → Type) (q407 : Rep q405 J q406) => have q414 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q406 (@Transfer.Prog.models_empty q405) q407 :); have q421 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q29 _ (fun i => Bool × Bool) q414 q420 :); have q422 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q421 :); have q423 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i =>
        q406 i × Bool × Bool) (@Transfer.Prog.models_empty q405) q422 :); have q444 := (fun (q408 : ShelfModel.Sample → ℕ) (q409 : Rep q405 k q408) => have q415 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q408 q414 q409 :);
        have q424 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q408 (@Transfer.Prog.models_empty q405) q409 :); have q425 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q424 :);
        have q426 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q408 i)) (@Transfer.Prog.models_empty q405) q425 :); have q442 := (fun (q410 : ShelfModel.Sample → Type) (q411 : Rep q405 U q410) =>
        have q416 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q410 q415 q411 :); have q427 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q410 (@Transfer.Prog.models_empty q405) q411 :); have q440 := (fun
        (q412 : ShelfModel.Sample → ℕ) (q413 : Rep q405 h q412) => have q417 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q412 q416 q413 :); have q428 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ h _ q412 q427 q413 :); have q429 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q428 :); have q430 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q77 _ (fun i => Std.Window (q410 i)
        (q412 i)) q427 q429 :); have q431 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q430 :); have q432 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q80 _ (fun i => q410 i × Std.Window (q410 i)
        (q412 i)) q426 q431 :); have q433 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q432 :); have q434 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q83 _ (fun i => Fin (q408 i) × q410 i × Std.Window (q410 i)
        (q412 i)) q423 q433 :); have q435 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q434 :); have q436 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q89 _ (fun i => (q406 i × Bool × Bool) × Fin
        (q408 i) × q410 i × Std.Window (q410 i) (q412 i)) (@Transfer.Prog.models_empty q405) q435 :); have q437 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q406 i × Bool × Bool) q436 q422 :);
        have q438 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q437 :); have q439 := (@Transfer.Prog.fits q405 ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × ℕ) (fun ρ =>
        (ρ.1.1.1.2 × Bool × Bool) × Fin ρ.1.1.2 × ρ.1.2 × Std.Window ρ.1.2 ρ.2 → ρ.1.1.1.2 × Bool × Bool) (fun ρ => Prod.fst) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) k) U) h) (Arr q89 (Key J)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q406 i⟩, q408 i⟩, q410 i⟩, q412 i⟩) q417 q438 :); (Transfer.doneBase q405 _ q439 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q405 Type ℕ) q440 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q405 (Type 1) Type) q442 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q405 Type ℕ) q444 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q405 (Type 1) Type) q446 :)
      have q486 := fun (q1 : ShelfModel.Stage) => have q484 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q482 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2 i ≃ q2 i) q11 q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q480 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 k q7) => have q478 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 h q9) =>
        have q477 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q5 (q17.run i) → q2 (q17.run i) ≃ q2 (q17.run i)) (q19 : Rep q17.stage c q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2
        (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q8 q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q6 q17) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q26 (@Transfer.tr_std q17.stage Type Bool) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _
        (fun i => Bool × Bool) q25 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q5 (q17.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q17.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q32 (@Transfer.tr_std q17.stage Type Bool) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q5 (q17.run i) × Bool × Bool) × Bool) q24 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q7 (q17.run i)) → (q5 (q17.run i) × Bool × Bool) × Bool) q24 q36 :); have q38 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin (q7 (q17.run i)) × (Fin (q7 (q17.run i)) → (q5 (q17.run i) × Bool × Bool) × Bool)) q21 q38 :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q476 := (fun (q41 : Reidx q17.stage) (q42 : (i : ShelfModel.Sample) → q2 (q17.run (q41.run i)) → Fin (q7 (q17.run (q41.run i))) × (Fin (q7 (q17.run
        (q41.run i))) → (q5 (q17.run (q41.run i)) × Bool × Bool) × Bool)) (q43 : Rep q41.stage g q42) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q41.run i)))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q3 q17) q41) :); have q474 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q41.stage i q45) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ i _ q45 q49 q46 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q2 (q17.run
        (q41.run i))) (q45 i)) (@Transfer.Prog.models_empty q41.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q2 (q17.run (q41.run i))) (q45 i)) q53 q52 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q56 _ (fun i => Std.Window (q2 (q17.run (q41.run i))) (q45 i) × Std.Window (q2 (q17.run
        (q41.run i))) (q45 i)) q49 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q57 :); have q472 := (fun (q47 : ShelfModel.Sample → ℕ) (q48 : Rep q41.stage t q47) => have q471 := (fun (q59 : Reidx q41.stage)
        (q60 : (i : ShelfModel.Sample) → q2 (q17.run (q41.run (q59.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run i)))) (q45 (q59.run i)) × Std.Window (q2 (q17.run (q41.run (q59.run i)))) (q45 (q59.run i)))
        (q61 : Rep q59.stage w q60) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q41.run (q59.run i)))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q17) q41) q59) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage Type Bool) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q64 (@Transfer.tr_std q59.stage Type Bool) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Bool × Bool) q63 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q41.run (q59.run i))) × Bool × Bool) (@Transfer.Prog.models_empty q59.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run (q41.run
        (q59.run i)))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q41) q59) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7 (q17.run (q41.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q41.run
        (q59.run i)))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q41) q59) :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q41) q59 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ h _ (fun i => q9 (q17.run (q41.run (q59.run i)))) q73 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q77 _
        (fun i => Std.Window (q2 (q17.run (q41.run (q59.run i)))) (q9 (q17.run (q41.run (q59.run i))))) q73 q76 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :); have q81 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q80 _ (fun i => q2 (q17.run (q41.run (q59.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run i)))) (q9 (q17.run (q41.run (q59.run i))))) q72 q79 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q83 _ (fun i => Fin (q7 (q17.run (q41.run (q59.run i)))) × q2 (q17.run (q41.run (q59.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run i))))
        (q9 (q17.run (q41.run (q59.run i))))) q69 q82 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :); have q470 := (fun (q86 : Reidx q59.stage) (q87 : (i : ShelfModel.Sample) → (q5 (q17.run (q41.run (q59.run
        (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run (q41.run (q59.run
        (q86.run i)))))) (q88 : Rep q86.stage d q87) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q86.stage) (@Transfer.tr_std q86.stage Type Bool) :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q95 (@Transfer.tr_std q86.stage Type Bool) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :); have q98 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q41) q59) q86 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q41.run (q59.run (q86.run i))))) (@Transfer.Prog.models_empty q86.stage) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Bool × Bool) q99 q97 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) (@Transfer.Prog.models_empty q86.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _
        (fun i => Fin (q7 (q17.run (q41.run (q59.run (q86.run i)))))) (@Transfer.Prog.models_empty q86.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
        (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q41) q59) q86))) :); have q104 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q41) q59) q86 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q41.run (q59.run (q86.run i))))) (@Transfer.Prog.models_empty q86.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ h _ (fun i => q9 (q17.run (q41.run (q59.run (q86.run i))))) q105 (Rep.reidx q74 q86) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q77 _ (fun i => Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i)))))) q105 q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q80 _ (fun i => q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run (q41.run
        (q59.run (q86.run i)))))) q103 q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q83 _ (fun i => Fin (q7 (q17.run (q41.run (q59.run
        (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i)))))) q102 q111 :); have q113 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q89 _ (fun i => (q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run
        (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i)))))) (@Transfer.Prog.models_empty q86.stage) q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q2 (q17.run (q41.run (q59.run (q86.run i)))))) q114 (@Transfer.Prog.rep_readType _ _ _ _ _ q105) :); have q200 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q8 q17) q41) q59) q86 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q41.run (q59.run (q86.run i))))) q105 q98 :); have q202 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run (q41.run (q59.run (q86.run i))))) q201 q200 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q17.run (q41.run (q59.run (q86.run i))))) q202
        (Rep.reidx q74 q86) :); have q204 := (Rep.reidx (@Rep.reidx _ q20 _ c _ (@Rep.reidx _ q20 _ c q18 q19 q41) q59) q86 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q20 _ c _ (fun i => q18
        (q41.run (q59.run (q86.run i)))) q203 q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ (fun i => q42 (q59.run (q86.run i))) q205
        (@Rep.reidx _ q44 _ g _ (@Rep.reidx _ q44 _ g q42 q43 q59) q86) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ (std true) _ (fun i => true) q206 (@Transfer.tr_std q86.stage Bool true) :);
        have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q199) _ q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q2 (q17.run (q41.run (q59.run (q86.run i))))))
        (@Transfer.Prog.models_empty q86.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q105) :); have q210 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q115 :); have q211 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q90 _ (fun i => (q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run
        (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i))))) → Std.State (q2 (q17.run (q41.run (q59.run (q86.run i)))))) q209 q210 :); have q212 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) q90) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q90) q91 (fun i => ⟨⟨PUnit.unit, Std.State
        (q2 (q17.run (q41.run (q59.run (q86.run i)))))⟩, (q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2
        (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i))))) → Std.State (q2 (q17.run (q41.run (q59.run (q86.run i)))))⟩) (fun i => Std.link (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run
        (q86.run i))) true) q211 q208 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q45 (q59.run (q86.run i))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx (Rep.reidx q46 q59) q86) :);
        have q244 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q243 (@Transfer.tr_std q86.stage ℕ 1) :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q244 :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q216 _ (fun i => q45 (q59.run (q86.run i)) + 1) q105 q245 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q47 (q59.run
        (q86.run i))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx (Rep.reidx q48 q59) q86) :); have q248 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q247 (@Transfer.tr_std q86.stage ℕ 1) :);
        have q249 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q248 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q92 _ (fun i => q47 (q59.run (q86.run i)) + 1) q246 q249 :);
        have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))) (@Transfer.Prog.models_empty q86.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q105 (Rep.reidx (Rep.reidx q46 q59) q86))) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q45 (q59.run
        (q86.run i))) q105 (Rep.reidx (Rep.reidx q46 q59) q86) :); have q253 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i =>
        Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))) q251 q253 :); have q255 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q254 :); have q256 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q56 _ (fun i => Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))) q105 q255 :);
        have q257 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q62 _ (fun i => q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run
        (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))) (@Transfer.Prog.models_empty q86.stage) q257 :);
        have q259 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q227 _ (fun i => Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)) + 1)) q258 (@Transfer.Prog.rep_readType _ _ _ _ _ q246) :);
        have q285 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q284) _ q252 :); have q286 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q278 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q62) q227) q228 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run
        (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))⟩, Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run
        (q86.run i)) + 1)⟩) (fun i => Equiv.refl (q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run
        (q86.run i))))) (q45 (q59.run (q86.run i))))) q259 q285 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q62 _ w _ (fun i => q60 (q86.run i)) q286 (@Rep.reidx _ q62 _ w q60 q61 q86) :);
        have q288 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q62 q227 q228 w) _ q287 :); have q289 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
        Std.Window ρ.1.1.2 ρ.1.2) q227 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty U) q216) q92) (HEquiv.eval q228 w) (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q41.run (q59.run (q86.run i))))⟩, q45 (q59.run (q86.run i)) + 1⟩, q47 (q59.run (q86.run i)) + 1⟩) (fun i => DFunLike.coe
        (Equiv.refl (q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run
        (q86.run i))))) (q60 (q86.run i))) q250 q288 :); have q290 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q242) _ q289 :); have q291 := (@Transfer.Prog.models_push q86.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (State U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) q90) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q90) q91) q93 (fun i => ⟨⟨⟨PUnit.unit, Std.State (q2 (q17.run (q41.run (q59.run (q86.run i)))))⟩, (q5
        (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q9 (q17.run
        (q41.run (q59.run (q86.run i))))) → Std.State (q2 (q17.run (q41.run (q59.run (q86.run i)))))⟩, Std.link (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) true⟩) (fun i => ⟨q45 (q59.run (q86.run i)) + 1, (q47 (q59.run
        (q86.run i)) + 1, DFunLike.coe (Equiv.refl (q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run
        (q86.run i))))) (q45 (q59.run (q86.run i))))) (q60 (q86.run i)))⟩) q212 q290 :); have q292 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (State U) q90 q91 q93) _ q291 :); have q293 := (@Transfer.Prog.models_push q86.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q90 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q89) (State U)) q94 (fun i =>
        ⟨⟨PUnit.unit, (q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run
        (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i)))))⟩, Std.State (q2 (q17.run (q41.run (q59.run (q86.run i)))))⟩) (fun i => Std.link (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) true ⟨q45 (q59.run
        (q86.run i)) + 1, (q47 (q59.run (q86.run i)) + 1, DFunLike.coe (Equiv.refl (q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2
        (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))))) (q60 (q86.run i)))⟩) q115 q292 :); have q294 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q89 _ d _ q87 q293 q88 :);
        have q295 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q89 (State U) q94 d) _ q294 :); have q392 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) q20 _ c _ (fun i => q18 (q41.run (q59.run
        (q86.run i)))) q202 q204 :); have q393 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)) q44 _ g _ (fun i => q42 (q59.run (q86.run i))) q392 (Rep.reidx
        (@Rep.reidx _ q44 _ g q42 q43 q59) q86) :); have q394 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q45 (q59.run (q86.run i))) q393 (Rep.reidx (Rep.reidx q46 q59) q86) :);
        have q395 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q391) _ q394 :); have q396 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45
        (q59.run (q86.run i)))) q105 q253 :); have q397 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q41.run (q59.run (q86.run i))))) q396 q98 :); have q398 := (@Transfer.Prog.models_push q86.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net q50 U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q50) J) (net c g i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q41.run (q59.run (q86.run i))))⟩, Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i)))))
        (q45 (q59.run (q86.run i)))⟩, q5 (q17.run (q41.run (q59.run (q86.run i))))⟩) (fun i => Std.net (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) (q45 (q59.run (q86.run i)))) q397 q395 :);
        have q399 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q20 _ c _ (fun i => q18 (q41.run (q59.run (q86.run i)))) q398 q204 :); have q400 := (Transfer.Prog.rep_read _ _ _ _ _ (@move._proof_1 U q50 J
        (net c g i) c) _ q399 :); have q401 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q62 _ (fun i => q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run
        (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))) q258 q257 :); have q402 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q401 :);
        have q403 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm q62) _ (fun i => q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window
        (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) ≃ q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2
        (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))) q102 q402 :); have q404 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) (HPerm q62))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) (HPerm q62)) (move (net c g i) c) (fun i => ⟨⟨PUnit.unit, q5 (q17.run (q41.run (q59.run
        (q86.run i)))) × Bool × Bool⟩, q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45
        (q59.run (q86.run i))) ≃ q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run
        (q86.run i)))⟩) (fun i => Std.move (Std.net (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) (q45 (q59.run (q86.run i)))) (q18 (q41.run (q59.run (q86.run i))))) q403 q400 :);
        have q449 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q448) _ (@Transfer.Prog.models_push _ _ _ _ _ h _ _ (@Transfer.Prog.models_push _ _ _ q4 _ U _ _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q99 q200) q104)
        (Rep.reidx q74 q86)) :); have q450 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) q114 q101 :); have q451 := (@Transfer.Prog.models_push q86.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q89 (Key J)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q89) (Key J)) key
        (fun i => ⟨⟨PUnit.unit, (q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q41.run (q59.run (q86.run i))))) × q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run
        (q86.run i))))) (q9 (q17.run (q41.run (q59.run (q86.run i)))))⟩, q5 (q17.run (q41.run (q59.run (q86.run i)))) × Bool × Bool⟩) (fun i => Prod.fst) q450 q449 :); have q452 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q89 _ d _ q87 q451 q88 :); have q453 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q89 (Key J) key d) _ q452 :); have q454 := (@Transfer.Prog.models_push q86.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Key J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) (HPerm q62)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) (HPerm q62)) (move (net c g i) c)) (ieval key d) (fun i => ⟨⟨⟨PUnit.unit, q5 (q17.run (q41.run (q59.run
        (q86.run i)))) × Bool × Bool⟩, q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45
        (q59.run (q86.run i))) ≃ q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run
        (q86.run i)))⟩, Std.move (Std.net (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) (q45 (q59.run (q86.run i)))) (q18 (q41.run (q59.run (q86.run i))))⟩) (fun i => (q87 i).1) q404 q453 :);
        have q455 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q62 q62) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q62) q62) q309 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run
        (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))⟩, q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run
        (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))⟩) (fun i => Std.move (Std.net (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) (q45 (q59.run (q86.run i)))) (q18 (q41.run (q59.run (q86.run i)))) (q87 i).1) q401
        (Transfer.Prog.rep_read _ _ _ _ _ q326 _ q454) :); have q456 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q62 _ w _ (fun i => q60 (q86.run i)) q455 (@Rep.reidx _ q62 _ w q60 q61 q86) :);
        have q457 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q62 q62 q309 w) _ q456 :); have q458 := (@Transfer.Prog.models_push q86.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q62
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q278 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q62) q227) q228) q310 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2
        (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)))⟩, Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i)) + 1)⟩, Equiv.refl (q2 (q17.run (q41.run (q59.run
        (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))))⟩) (fun i => DFunLike.coe (Std.move
        (Std.net (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) (q45 (q59.run (q86.run i)))) (q18 (q41.run (q59.run (q86.run i)))) (q87 i).1) (q60 (q86.run i))) q286 q457 :); have q459 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 q62 q227 q228 q310) _ q458 :); have q460 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q47 (q59.run (q86.run i))) q246 (Rep.reidx (Rep.reidx q48 q59) q86) :);
        have q461 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q227 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q216) t) q311 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q41.run (q59.run (q86.run i))))⟩, q45
        (q59.run (q86.run i)) + 1⟩, q47 (q59.run (q86.run i))⟩) (fun i => DFunLike.coe (Equiv.refl (q2 (q17.run (q41.run (q59.run (q86.run i)))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run
        (q86.run i))) × Std.Window (q2 (q17.run (q41.run (q59.run (q86.run i))))) (q45 (q59.run (q86.run i))))) (DFunLike.coe (Std.move (Std.net (q18 (q41.run (q59.run (q86.run i)))) (q42 (q59.run (q86.run i))) (q45 (q59.run (q86.run i))))
        (q18 (q41.run (q59.run (q86.run i)))) (q87 i).1) (q60 (q86.run i)))) q460 q459 :); have q462 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q325) _ q461 :); have q463 := (Transfer.tr_eq _ _ (ieval q94 d)
        (slot i t q310) _ _ q295 q462 :); have q468 := (fun (q464 : ShelfModel.Sample) => let q465 := (q59.run (q86.run q464) :); let q466 := (q17.run (q41.run q465) :); (@q0 (q2 q466) (q5 q466) (q7 q466) (q9 q466) (q18 (q41.run q465))
        (q42 q465) (q45 q465) (q47 q465) (q60 (q86.run q464)) (q87 q464) :) :); (Transfer.doneBase q86.stage _ (Transfer.finish _ _ q463 q468) :) :); (Transfer.discharge _ _ q89 _ _ q85 q470 :) :);
        (Transfer.discharge _ _ q62 _ _ q58 q471 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type ℕ) q472 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type ℕ) q474 :) :);
        (Transfer.discharge _ _ q44 _ _ q40 q476 :) :); (Transfer.discharge _ _ q20 _ _ q16 q477 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q478 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q480 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q482 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q484 :)
      exact Transfer.doneClose _ _ q486); clear U J k h c g kick_right i t w d; intro U J k h c g i t w d); rfl

set_option maxHeartbeats 4000000 in
theorem pick (i : ℕˢ) (w : Window U i) (d : Dice U J k h) (b : Bit) :
    link c g h b (cell i 0 w) d =
      let s := select i d
      slot i (hval (ifst s)) (point (ifst (isnd s)) (isnd (isnd s)) w) := by
  (suffices q0 : ∀ {U J : Type} {k h : ℕ} (c : J → U ≃ U) (g : U → Fin k × (Fin k → (J × Bool × Bool) × Bool)) (b : Bool) (i : ℕ) (w : Std.Window U i) (d : (J × Bool × Bool) × Fin k × U × Std.Window U h), Std.link c g b
     ⟨i, (0, w)⟩ d = ⟨i + 1, ((Std.select i d).1.val, DFunLike.coe (Equiv.refl (U × Std.Window U i × Std.Window U i)) ((Std.select i d).2.1, (Std.select i d).2.2, w))⟩ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q28 := ProdObj Bit Bit
      let q43 := Arr U (Ticket k J)
      let q54 := Window U i
      let q69 := Window U h
      let q72 := ProdObj U q69
      let q75 := Seat k U q69
      let q81 := Dice U J k h
      let q82 := Arr q81 (State U)
      let q83 := ieval (link c g h b) (cell i 0 w)
      have q105 := @ieval._proof_1 (State U) q82 (link c g h b) (cell i 0 w)
      have q189 := fun (q106 : ShelfModel.Stage) => have q187 := (fun (q107 : ShelfModel.Sample → Type) (q108 : Rep q106 J q107) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q107
        (@Transfer.Prog.models_empty q106) q108 :); have q185 := (fun (q109 : ShelfModel.Sample → Type) (q110 : Rep q106 U q109) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q109
        (@Transfer.Prog.models_empty q106) q110 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q109 q112 q110 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q109 i ≃ q109 i) q111 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q115 :); have q184 := (fun (q117 : Reidx q106)
        (q118 : (i : ShelfModel.Sample) → q107 (q117.run i) → q109 (q117.run i) ≃ q109 (q117.run i)) (q119 : Rep q117.stage c q118) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q109 (q117.run i))
        (@Transfer.Prog.models_empty q117.stage) (Rep.reidx q110 q117) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q107 (q117.run i)) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx q108 q117) :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q117.stage) (@Transfer.tr_std q117.stage Type Bool) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q127 (@Transfer.tr_std q117.stage Type Bool) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _
        (fun i => Bool × Bool) q126 q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q107 (q117.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q117.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q132 (@Transfer.tr_std q117.stage Type Bool) :); have q134 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q133 :); have q182 := (fun (q120 : ShelfModel.Sample → ℕ) (q121 : Rep q117.stage k q120) => have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q120
        (@Transfer.Prog.models_empty q117.stage) q121 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q120 i))
        (@Transfer.Prog.models_empty q117.stage) q124 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q107 (q117.run i) × Bool × Bool) × Bool) q125 q134 :);
        have q136 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q120 i) → (q107
        (q117.run i) × Bool × Bool) × Bool) q125 q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin
        (q120 i) × (Fin (q120 i) → (q107 (q117.run i) × Bool × Bool) × Bool)) q122 q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q139 :); have q181 := (fun (q141 : Reidx q117.stage)
        (q142 : (i : ShelfModel.Sample) → q109 (q117.run (q141.run i)) → Fin (q120 (q141.run i)) × (Fin (q120 (q141.run i)) → (q107 (q117.run (q141.run i)) × Bool × Bool) × Bool)) (q143 : Rep q141.stage g q142) =>
        have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q109 (q117.run (q141.run i))) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx (Rep.reidx q110 q117) q141) :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ J _ (fun i => q107 (q117.run (q141.run i))) q148 (Rep.reidx (Rep.reidx q108 q117) q141) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q120 (q141.run i)) q149
        (Rep.reidx q121 q141) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q109 (q117.run (q141.run i)))) (@Transfer.Prog.models_empty q141.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q148) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q107 (q117.run (q141.run i))) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx
        (Rep.reidx q108 q117) q141) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q156 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q141.stage) (@Transfer.tr_std q141.stage Type Bool)) (@Transfer.tr_std q141.stage Type Bool))) :); have q158 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q107 (q117.run (q141.run i)) × Bool × Bool) (@Transfer.Prog.models_empty q141.stage) q158 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q120 (q141.run i)) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx q121 q141) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q120 (q141.run i))) (@Transfer.Prog.models_empty q141.stage) q161 :); have q179 := (fun (q144 : ShelfModel.Sample → Bool)
        (q145 : Rep q141.stage b q144) => have q177 := (fun (q146 : ShelfModel.Sample → ℕ) (q147 : Rep q141.stage h q146) => have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q146 q150 q147 :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q118 (q141.run i)) q151 (@Rep.reidx _ _ _ c q118 q119 q141) :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q43 _ g _ q142 q152 q143 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ q144 q153 q145 :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q146 q148 q147 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q69 _ (fun i => Std.Window (q109 (q117.run (q141.run i))) (q146 i)) q148 q164 :); have q166 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q72 _ (fun i => q109 (q117.run (q141.run i)) × Std.Window (q109 (q117.run (q141.run i))) (q146 i)) q162 q166 :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q167 :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q75 _ (fun i => Fin (q120 (q141.run i)) × q109 (q117.run (q141.run i)) × Std.Window (q109 (q117.run (q141.run i))) (q146 i)) q159 q168 :);
        have q170 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q81 _ (fun i => (q107 (q117.run (q141.run i)) × Bool × Bool) × Fin (q120
        (q141.run i)) × q109 (q117.run (q141.run i)) × Std.Window (q109 (q117.run (q141.run i))) (q146 i)) (@Transfer.Prog.models_empty q141.stage) q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _
        (fun i => Std.State (q109 (q117.run (q141.run i)))) q171 (@Transfer.Prog.rep_readType _ _ _ _ _ q148) :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q172 :); have q174 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q82 _ (fun i => (q107 (q117.run (q141.run i)) × Bool × Bool) × Fin (q120 (q141.run i)) × q109 (q117.run (q141.run i)) × Std.Window (q109 (q117.run (q141.run i))) (q146 i) → Std.State (q109 (q117.run
        (q141.run i)))) q155 q173 :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q174 :); have q176 := (@Transfer.Prog.fits q141.stage
        ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) × Bool) (fun ρ =>
        Std.State ρ.1.1.1.1.1.1.2 → Std.Dice ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 → Std.State ρ.1.1.1.1.1.1.2) (fun ρ => Std.link ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool))) (fun ρ => Bool) Bit (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × (ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q43 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) h) c) g) b) (Op
        (State U) q81) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q109 (q117.run (q141.run i))⟩, q107 (q117.run (q141.run i))⟩, q120 (q141.run i)⟩, q146 i⟩, q118 (q141.run i)⟩, q142 i⟩, q144 i⟩) q154 q175 :); (Transfer.doneBase q141.stage _ q176 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141.stage Type ℕ) q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141.stage Type Bool) q179 :) :); (Transfer.discharge _ _ q43 _ _ q140 q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117.stage Type ℕ) q182 :) :); (Transfer.discharge _ _ (Net U J) _ _ q116 q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q185 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q187 :)
      have q229 := fun (q203 : ShelfModel.Stage) => have q227 := (fun (q204 : ShelfModel.Sample → ℕ) (q205 : Rep q203 i q204) => have q225 := (fun (q206 : ShelfModel.Sample → ℕ) (q207 : @Rep q203 (fixed ℕ) (fun i => ℕ) 0 q206) =>
        have q223 := (fun (q208 : ShelfModel.Sample → Type) (q209 : Rep q203 U q208) => have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q208 (@Transfer.Prog.models_empty q203) q209 :);
        have q211 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q204 q210 q205 :); have q212 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q211 :); have q222 := (fun (q213 : Reidx q203)
        (q214 : (i : ShelfModel.Sample) → Std.Window (q208 (q213.run i)) (q204 (q213.run i))) (q215 : Rep q213.stage w q214) => have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q208 (q213.run i))
        (@Transfer.Prog.models_empty q213.stage) (Rep.reidx q209 q213) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q204 (q213.run i)) q216 (Rep.reidx q205 q213) :);
        have q218 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => q206 (q213.run i)) q217 (Rep.reidx q207 q213) :); have q219 := (Transfer.Prog.models_push _ (fun ρ =>
        Std.Window ρ.1.1.2 ρ.1.2) q54 _ w _ q214 q218 q215 :); have q220 := (Transfer.Prog.rep_readType _ (fun ρ => Std.State ρ.2) _ _ q216 :); have q221 := (@Transfer.Prog.fits q213.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)
        (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q54 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty U) i) 0) w) (State U) (fun i => ⟨⟨⟨⟨PUnit.unit, q208 (q213.run i)⟩, q204 (q213.run i)⟩, q206 (q213.run i)⟩, q214 i⟩) q219 q220 :); (Transfer.doneBase q213.stage _ q221 :) :);
        (Transfer.discharge _ _ q54 _ _ q212 q222 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q203 (Type 1) Type) q223 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q203 Type ℕ) q225 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q203 Type ℕ) q227 :)
      let q241 := i + 1
      let q244 := ProdObj U q54
      let q245 := Seat k U q54
      let q246 := ieval (select i) d
      let q247 := ifst q246
      let q248 := hval q247
      let q257 := Window U q241
      let q258 := Tile U q54
      let q259 := isnd q246
      let q260 := ifst q259
      let q261 := isnd q259
      let q262 := point q260 q261 w
      let q263 := HEquiv.eval (tile U i) q262
      have q277 := fun (q238 : ShelfModel.Stage) => have q275 := (fun (q239 : ShelfModel.Sample → ℕ) (q240 : Rep q238 q241 q239) => have q273 := (fun (q242 : ShelfModel.Sample → ℕ) (q243 : Rep q238 q248 q242) => have q271 := (fun
        (q249 : ShelfModel.Sample → Type) (q250 : Rep q238 U q249) => have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q249 (@Transfer.Prog.models_empty q238) q250 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q241 _ q239 q251 q240 :); have q253 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q252 :); have q270 := (fun (q254 : Reidx q238) (q255 : (i : ShelfModel.Sample) → Std.Window (q249 (q254.run i))
        (q239 (q254.run i))) (q256 : Rep q254.stage q263 q255) => have q264 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q249 (q254.run i)) (@Transfer.Prog.models_empty q254.stage) (Rep.reidx q250 q254) :);
        have q265 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q241 _ (fun i => q239 (q254.run i)) q264 (Rep.reidx q240 q254) :); have q266 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q248 _ (fun i => q242
        (q254.run i)) q265 (Rep.reidx q243 q254) :); have q267 := (Transfer.Prog.models_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q257 _ q263 _ q255 q266 q256 :); have q268 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.State ρ.2) _ _ q264 :); have q269 := (@Transfer.Prog.fits q254.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ =>
        ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q257 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q241) q248) q263) (State U) (fun i => ⟨⟨⟨⟨PUnit.unit, q249 (q254.run i)⟩, q239 (q254.run i)⟩, q242
        (q254.run i)⟩, q255 i⟩) q267 q268 :); (Transfer.doneBase q254.stage _ q269 :) :); (Transfer.discharge _ _ q257 _ _ q253 q270 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q238 (Type 1) Type) q271 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q238 Type ℕ) q273 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q238 Type ℕ) q275 :)
      let q326 := Arr q81 q245
      have q338 := fun (q283 : ShelfModel.Stage) => have q300 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q283) (@Transfer.tr_std q283 Type Bool) :);
        have q301 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q300 (@Transfer.tr_std q283 Type Bool) :); have q302 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q301 :); have q336 := (fun
        (q284 : ShelfModel.Sample → ℕ) (q285 : Rep q283 i q284) => have q334 := (fun (q286 : ShelfModel.Sample → Type) (q287 : Rep q283 J q286) => have q299 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q286
        (@Transfer.Prog.models_empty q283) q287 :); have q303 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q299 q302 :); have q304 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q303 :);
        have q305 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q286 i × Bool × Bool) (@Transfer.Prog.models_empty q283) q304 :); have q332 := (fun (q288 : ShelfModel.Sample → ℕ) (q289 : Rep q283 k q288) =>
        have q306 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q288 (@Transfer.Prog.models_empty q283) q289 :); have q307 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q306 :);
        have q308 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q288 i)) (@Transfer.Prog.models_empty q283) q307 :); have q330 := (fun (q290 : ShelfModel.Sample → Type) (q291 : Rep q283 U q290) =>
        have q294 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q290 (@Transfer.Prog.models_empty q283) q291 :); have q295 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q286 q294 q287 :);
        have q296 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q288 q295 q289 :); have q318 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q284 q294 q285 :); have q319 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q318 :); have q320 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => Std.Window (q290 i) (q284 i)) q294 q319 :); have q321 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q320 :); have q322 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q244 _ (fun i => q290 i × Std.Window (q290 i) (q284 i)) q308 q321 :); have q323 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q322 :); have q328 := (fun (q292 : ShelfModel.Sample → ℕ) (q293 : Rep q283 h q292) => have q297 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q292 q296 q293 :);
        have q298 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q284 q297 q285 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q292 q294 q293 :); have q310 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Std.Window ρ.1.2 ρ.2) _ _ q309 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q69 _ (fun i => Std.Window (q290 i) (q292 i)) q294 q310 :); have q312 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q311 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q72 _ (fun i => q290 i × Std.Window (q290 i) (q292 i)) q308 q312 :); have q314 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q313 :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q75 _ (fun i => Fin (q288 i) × q290 i × Std.Window (q290 i) (q292 i)) q305 q314 :); have q316 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q315 :); have q317 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q81 _ (fun i => (q286 i × Bool × Bool) × Fin (q288 i) × q290 i × Std.Window (q290 i) (q292 i)) (@Transfer.Prog.models_empty q283) q316 :);
        have q324 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q245 _ (fun i => Fin (q288 i) × q290 i × Std.Window (q290 i) (q284 i)) q317 q323 :); have q325 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q324 :);
        have q327 := (@Transfer.Prog.fits q283 ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => Std.Dice ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 → Fin ρ.1.1.2 × ρ.1.1.1.1.2 × Std.Window ρ.1.1.1.1.2 ρ.2) (fun ρ =>
        Std.select ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) J) k) h) i) q326 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q290 i⟩, q286 i⟩, q288 i⟩, q292 i⟩, q284 i⟩) q298 q325 :); (Transfer.doneBase q283 _ q327 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q283 Type ℕ) q328 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q283 (Type 1) Type) q330 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q283 Type ℕ) q332 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q283 (Type 1) Type) q334 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q283 Type ℕ) q336 :)
      let q354 := ProdObj q54 q54
      let q377 := HEquiv q258 q257
      have q383 := fun (q359 : ShelfModel.Stage) => have q381 := (fun (q360 : ShelfModel.Sample → Type) (q361 : Rep q359 U q360) => have q364 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q360
        (@Transfer.Prog.models_empty q359) q361 :); have q379 := (fun (q362 : ShelfModel.Sample → ℕ) (q363 : Rep q359 i q362) => have q365 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q362 q364 q363 :);
        have q366 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q365 :); have q367 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => Std.Window (q360 i) (q362 i))
        (@Transfer.Prog.models_empty q359) q366 :); have q368 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => Std.Window (q360 i) (q362 i)) q367 q366 :); have q369 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q368 :); have q370 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q354 _ (fun i => Std.Window (q360 i) (q362 i) × Std.Window (q360 i) (q362 i)) q364 q369 :); have q371 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q370 :); have q372 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q258 _ (fun i => q360 i × Std.Window (q360 i) (q362 i) × Std.Window (q360 i) (q362 i)) (@Transfer.Prog.models_empty q359) q371 :);
        have q373 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q241 _ (fun i => q362 i + 1) q364 (@Transfer.Prog.rep_read q359 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ (@Transfer.Prog.models_push q359 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q359 (PUnit.{1}) _ _ _ i _ q362 (@Transfer.Prog.models_empty q359) q363) (@Transfer.tr_std q359 ℕ _))) :); have q374 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q373 :);
        have q375 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q257 _ (fun i => Std.Window (q360 i) (q362 i + 1)) q372 q374 :); have q376 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q375 :);
        have q378 := (@Transfer.Prog.fits q359 ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2 ≃ ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2) (fun ρ => Equiv.refl
        (ρ.1.2 × Std.Window ρ.1.2 ρ.2 × Std.Window ρ.1.2 ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) i) q377 (fun i =>
        ⟨⟨PUnit.unit, q360 i⟩, q362 i⟩) q365 q376 :); (Transfer.doneBase q359 _ q378 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q359 Type ℕ) q379 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q359 (Type 1) Type) q381 :)
      have q423 := fun (q1 : ShelfModel.Stage) => have q421 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q419 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2 i ≃ q2 i) q11 q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q417 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 k q7) => have q415 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 h q9) =>
        have q414 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q5 (q17.run i) → q2 (q17.run i) ≃ q2 (q17.run i)) (q19 : Rep q17.stage c q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2
        (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q8 q17) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q6 q17) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q25 (@Transfer.tr_std q17.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _
        (fun i => Bool × Bool) q24 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q5 (q17.run i) × Bool × Bool)
        (@Transfer.Prog.models_empty q17.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q17.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Hop (Key J)) _ (fun i => (q5 (q17.run i) × Bool × Bool) × Bool) q23 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Trail k (Key J)) _ (fun i => Fin (q7 (q17.run i)) → (q5 (q17.run i) × Bool × Bool) × Bool) q23 q35 :); have q37 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ticket k J) _ (fun i => Fin (q7 (q17.run i)) × (Fin (q7 (q17.run i)) → (q5 (q17.run i) × Bool × Bool) × Bool)) q20 q37 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q413 := (fun (q40 : Reidx q17.stage) (q41 : (i : ShelfModel.Sample) → q2 (q17.run (q40.run i)) → Fin (q7 (q17.run (q40.run i))) × (Fin (q7 (q17.run
        (q40.run i))) → (q5 (q17.run (q40.run i)) × Bool × Bool) × Bool)) (q42 : Rep q40.stage g q41) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q40.run i)))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q3 q17) q40) :); have q411 := (fun (q44 : ShelfModel.Sample → Bool) (q45 : Rep q40.stage b q44) => have q409 := (fun (q46 : ShelfModel.Sample → ℕ)
        (q47 : Rep q40.stage i q46) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q46 q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q49 :); have q408 := (fun
        (q51 : Reidx q40.stage) (q52 : (i : ShelfModel.Sample) → Std.Window (q2 (q17.run (q40.run (q51.run i)))) (q46 (q51.run i))) (q53 : Rep q51.stage w q52) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i =>
        q5 (q17.run (q40.run (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q40) q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std q51.stage Type Bool) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q56 (@Transfer.tr_std q51.stage Type Bool) :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q55 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q40.run (q51.run i))) × Bool × Bool) (@Transfer.Prog.models_empty q51.stage) q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run (q40.run (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q40) q51) :);
        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7 (q17.run (q40.run (q51.run i)))))
        (@Transfer.Prog.models_empty q51.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q17.run (q40.run (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q40) q51) :); have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q40) q51 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q17.run (q40.run (q51.run i)))) q65 q66 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q69 _ (fun i => Std.Window (q2 (q17.run (q40.run (q51.run i)))) (q9 (q17.run
        (q40.run (q51.run i))))) q65 q68 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q72 _ (fun i => q2 (q17.run (q40.run
        (q51.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run i)))) (q9 (q17.run (q40.run (q51.run i))))) q64 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q73 :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q75 _ (fun i => Fin (q7 (q17.run (q40.run (q51.run i)))) × q2 (q17.run (q40.run (q51.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run i)))) (q9 (q17.run (q40.run (q51.run i))))) q61 q74 :);
        have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :); have q407 := (fun (q78 : Reidx q51.stage) (q79 : (i : ShelfModel.Sample) → (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7 (q17.run
        (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))) (q80 : Rep q78.stage d q79) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q78.stage) (@Transfer.tr_std q78.stage Type Bool) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q84 (@Transfer.tr_std q78.stage Type Bool) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q85 :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q17) q40) q51) q78 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q40.run (q51.run (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) q87 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => Bool × Bool) q88 q86 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Key J) _ (fun i => q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) (@Transfer.Prog.models_empty q78.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin k) _ (fun i => Fin (q7
        (q17.run (q40.run (q51.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q78.stage)
        (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q40) q51) q78))) :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q40) q51) q78 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _
        (fun i => q2 (q17.run (q40.run (q51.run (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q17.run (q40.run (q51.run
        (q78.run i))))) q94 (Rep.reidx q66 q78) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q69 _ (fun i => Std.Window (q2 (q17.run
        (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))) q94 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q72 _ (fun i => q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))) q92 q98 :);
        have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q75 _ (fun i => Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run
        (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))) q91 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q81 _ (fun i => (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run
        (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (State U) _ (fun i => Std.State (q2 (q17.run (q40.run (q51.run (q78.run i)))))) q103 (@Transfer.Prog.rep_readType _ _ _ _ _ q94) :); have q190 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q40) q51) q78 :);
        have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q17.run (q40.run (q51.run (q78.run i))))) q94 q87 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run
        (q40.run (q51.run (q78.run i))))) q191 q190 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q9 (q17.run (q40.run (q51.run (q78.run i))))) q192 (Rep.reidx q66 q78) :); have q194 := (Rep.reidx
        (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q18 q19 q40) q51) q78 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q18 (q40.run (q51.run (q78.run i)))) q193 q194 :);
        have q196 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Fin ρ.1.1.2 × (Fin ρ.1.1.2 → (ρ.1.1.1.2 × Bool × Bool) × Bool)) q43 _ g _ (fun i => q41 (q51.run (q78.run i))) q195 (@Rep.reidx _ q43 _ g _
        (@Rep.reidx _ q43 _ g q41 q42 q51) q78) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q44 (q51.run (q78.run i))) q196 (Rep.reidx (Rep.reidx q45 q51) q78) :);
        have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q189) _ q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (State U) _ (fun i => Std.State (q2 (q17.run (q40.run (q51.run (q78.run i))))))
        (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q94) :); have q200 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q201 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q82 _ (fun i => (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run
        (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i))))) → Std.State (q2 (q17.run (q40.run (q51.run (q78.run i)))))) q199 q200 :); have q202 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr (State U) q82) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q82) (link c g h b) (fun i =>
        ⟨⟨PUnit.unit, Std.State (q2 (q17.run (q40.run (q51.run (q78.run i)))))⟩, (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run
        (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i))))) → Std.State (q2 (q17.run (q40.run (q51.run (q78.run i)))))⟩) (fun i => Std.link (q18 (q40.run (q51.run
        (q78.run i)))) (q41 (q51.run (q78.run i))) (q44 (q51.run (q78.run i)))) q201 q198 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q46 (q51.run (q78.run i))) q94 (Rep.reidx
        (Rep.reidx q47 q51) q78) :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q230 (@Transfer.tr_std q78.stage ℕ 0) :); have q232 := (Transfer.Prog.models_push _ (fun ρ =>
        Std.Window ρ.1.1.2 ρ.1.2) q54 _ w _ (fun i => q52 (q78.run i)) q231 (@Rep.reidx _ q54 _ w q52 q53 q78) :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q229) _ q232 :);
        have q234 := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (State U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
        (State U) q82) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (State U)) q82) (link c g h b)) (cell i 0 w) (fun i => ⟨⟨⟨PUnit.unit, Std.State (q2
        (q17.run (q40.run (q51.run (q78.run i)))))⟩, (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run
        (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i))))) → Std.State (q2 (q17.run (q40.run (q51.run (q78.run i)))))⟩, Std.link (q18 (q40.run (q51.run (q78.run i)))) (q41 (q51.run (q78.run i))) (q44 (q51.run
        (q78.run i)))⟩) (fun i => ⟨q46 (q51.run (q78.run i)), (0, q52 (q78.run i))⟩) q202 q233 :); have q235 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q82 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q81) (State U)) q83 (fun i => ⟨⟨PUnit.unit, (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7
        (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))⟩, Std.State (q2 (q17.run (q40.run
        (q51.run (q78.run i)))))⟩) (fun i => Std.link (q18 (q40.run (q51.run (q78.run i)))) (q41 (q51.run (q78.run i))) (q44 (q51.run (q78.run i))) ⟨q46 (q51.run (q78.run i)), (0, q52 (q78.run i))⟩) q104
        (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q234) :); have q236 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q81 _ d _ q79 q235 q80 :); have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q81
        (State U) q83 d) _ q236 :); have q278 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ i _ _
        (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q47 q51) q78)) (@Transfer.tr_std _ ℕ _)) :); have q279 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q241 _ (fun i => q46 (q51.run
        (q78.run i)) + 1) q94 q278 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))) q94
        (@Transfer.Prog.rep_readType _ _ _ _ _ q230) :); have q281 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q280 :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q244 _ (fun i => q2 (q17.run (q40.run
        (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))) q92 q281 :); have q339 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q338) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q193 (Rep.reidx (Rep.reidx q47 q51) q78)) :); have q340 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q245 _ (fun i => Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2
        (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))) q103 (@Transfer.Prog.rep_readType _ _ _ _ _ q282) :);
        have q341 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q326 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q81) q245) (select i) (fun i => ⟨⟨PUnit.unit, (q5 (q17.run (q40.run (q51.run (q78.run i)))) × Bool × Bool) × Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run
        (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q9 (q17.run (q40.run (q51.run (q78.run i)))))⟩, Fin (q7 (q17.run (q40.run (q51.run (q78.run i))))) × q2 (q17.run (q40.run (q51.run
        (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩) (fun i => Std.select (q46 (q51.run (q78.run i)))) q340 q339 :); have q342 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q81 _ d _ q79 q341 q80 :); have q343 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q81 q245 (select i) d) _ q342 :); have q344 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 × ρ.2) (ProdObj (HFin k) q244) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (HFin k)) q244) q246 (fun i => ⟨⟨PUnit.unit, Fin (q7 (q17.run
        (q40.run (q51.run (q78.run i)))))⟩, q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩) (fun i => Std.select (q46 (q51.run (q78.run i)))
        (q79 i)) q282 q343 :); have q345 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (HFin k) q244 q246) _ q344 :); have q346 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q7 (q17.run (q40.run (q51.run
        (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) q190 :); have q347 := (@Transfer.Prog.models_push q78.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty k) q247 (fun i => ⟨PUnit.unit, q7 (q17.run (q40.run (q51.run (q78.run i))))⟩) (fun i => (Std.select (q46 (q51.run (q78.run i))) (q79 i)).1) q346 q345 :); have q348 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 k q247) _ q347 :); have q349 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q248 _ (fun i => (Std.select (q46 (q51.run (q78.run i))) (q79 i)).1.val) q279 q348 :); have q350 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q54 _ (fun i => Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q230) :);
        have q351 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ q230 :); have q352 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46
        (q51.run (q78.run i)))) q350 q351 :); have q353 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q352 :); have q355 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q354 _ (fun i => Std.Window (q2 (q17.run (q40.run
        (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))) q94 q353 :); have q356 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q355 :); have q357 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q258 _ (fun i => q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run
        (q78.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))) (@Transfer.Prog.models_empty q78.stage) q356 :); have q358 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q257 _ (fun i =>
        Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)) + 1)) q357 (@Transfer.Prog.rep_readType _ _ _ _ _ q279) :); have q384 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q383) _ q230 :);
        have q385 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q377 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q258) q257) (tile U i) (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window (q2
        (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩, Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)) + 1)⟩) (fun i => Equiv.refl (q2 (q17.run (q40.run (q51.run
        (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))))) q358 q384 :);
        have q386 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (HFin k) q244 q246) _ q344 :); have q387 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q244 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q54) q259 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q40.run (q51.run (q78.run i))))⟩, Std.Window (q2 (q17.run (q40.run
        (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩) (fun i => (Std.select (q46 (q51.run (q78.run i))) (q79 i)).2) q280 q386 :); have q388 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 U q54 q259) _ q387 :);
        have q389 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty U) q354) q260 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q40.run (q51.run (q78.run i))))⟩, Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window (q2 (q17.run
        (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩) (fun i => (Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.1) q355 q388 :); have q390 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 U q54 q259) _ q387 :);
        have q391 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q54 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q54) q54) q261 (fun i => ⟨⟨PUnit.unit, Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩, Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run
        (q78.run i)))⟩) (fun i => (Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.2) q352 q390 :); have q392 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q54 _ w _ (fun i => q52 (q78.run i)) q391
        (@Rep.reidx _ q54 _ w q52 q53 q78) :); have q393 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q54 q54 q261 w) _ q392 :); have q394 := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
        (fun ρ => ρ.1.2) q354 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty U) q354) q260) (ipair q261 w) (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q40.run (q51.run (q78.run i))))⟩, Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window
        (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩, (Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.1⟩) (fun i => ((Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.2, q52 (q78.run i))) q389 q393 :);
        have q395 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 U q354 q260 (ipair q261 w)) _ q394 :); have q396 := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ =>
        ρ.1.1.2) q258 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q377 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q258) q257) (tile U i)) q262 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window (q2
        (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)))⟩, Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i)) + 1)⟩, Equiv.refl (q2 (q17.run (q40.run (q51.run
        (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))))⟩) (fun i => ((Std.select (q46 (q51.run
        (q78.run i))) (q79 i)).2.1, (Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.2, q52 (q78.run i))) q385 q395 :); have q397 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q258 q257 (tile U i) q262) _ q396 :);
        have q398 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) q257 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q241) q248) q263 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q40.run (q51.run (q78.run i))))⟩, q46
        (q51.run (q78.run i)) + 1⟩, (Std.select (q46 (q51.run (q78.run i))) (q79 i)).1.val⟩) (fun i => DFunLike.coe (Equiv.refl (q2 (q17.run (q40.run (q51.run (q78.run i)))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46
        (q51.run (q78.run i))) × Std.Window (q2 (q17.run (q40.run (q51.run (q78.run i))))) (q46 (q51.run (q78.run i))))) ((Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.1, (Std.select (q46 (q51.run (q78.run i))) (q79 i)).2.2, q52
        (q78.run i))) q349 q397 :); have q399 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q277) _ q398 :); have q400 := (Transfer.tr_eq _ _ (ieval q83 d) (let s := q246; slot i (hval (ifst s)) (point (ifst (isnd s)) (isnd
        (isnd s)) w)) _ _ q237 q399 :); have q405 := (fun (q401 : ShelfModel.Sample) => let q402 := (q51.run (q78.run q401) :); let q403 := (q17.run (q40.run q402) :); (@q0 (q2 q403) (q5 q403) (q7 q403) (q9 q403) (q18 (q40.run q402))
        (q41 q402) (q44 q402) (q46 q402) (q52 (q78.run q401)) (q79 q401) :) :); (Transfer.doneBase q78.stage _ (Transfer.finish _ _ q400 q405) :) :); (Transfer.discharge _ _ q81 _ _ q77 q407 :) :);
        (Transfer.discharge _ _ q54 _ _ q50 q408 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage Type ℕ) q409 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage Type Bool) q411 :) :);
        (Transfer.discharge _ _ q43 _ _ q39 q413 :) :); (Transfer.discharge _ _ (Net U J) _ _ q16 q414 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q415 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q417 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q419 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q421 :)
      exact Transfer.doneClose _ _ q423); clear U J k h c g pick i w d b; intro U J k h c g b i w d); rfl

end Zig
end OAI.NumberTheory.EllipticRank.SAM
