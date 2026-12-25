-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open Classical
variable {s : AlphabetH}

def messages (s : AlphabetH) : NSA.Obj.{1} := Transfer.Prog.readType ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s)
abbrev Message (s : AlphabetH) : Type 1 := messages s

def Store.owner (x : Store s) : Owner s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Store (delta% ρ.2)) (fun ρ => Alphabet.Owner (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2).owner) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store (delta% ρ.2)) (stores s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) x) (owners s) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1)
                                                  (q5 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run i))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2
                                                  (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.2) (stores s) _ x _ q5 q7 q6 :);
                                                  have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Store ρ.2) (fun ρ =>
                                                  Alphabet.Owner ρ.1.2) (fun ρ => ρ.2.owner) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2) (stores s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                  (fixed Alphabet) Transfer.Prog.empty s) x) (owners s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (stores s) _ _
                                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                                                exact Transfer.doneClose _ _ q15))

@[simp] theorem clk_owner (x : Store s) (d) : (clk d x).owner = x.owner.tick d := by
  (suffices q0 : ∀ {s : Alphabet} (d : ℝ) (x : Alphabet.Store s), (DFunLike.coe (Alphabet.tick d) x).owner = Alphabet.Owner.tick x.owner d from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q19 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Alphabet.Store (q10 (q12.run i)))
        (q14 : Rep q12.stage (Socket.fn (clk d) x) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.2) (stores s) _ (Socket.fn (clk d) x) _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q15 :);
        have q18 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Store ρ.2) (fun ρ => Alphabet.Owner ρ.1.2) (fun ρ => ρ.2.owner) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2)
        (stores s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.fn (clk d) x)) (owners s) (fun i => ⟨⟨PUnit.unit, q10 (q12.run i)⟩, q13 i⟩) q16 q17 :);
        (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q21 :)
      have q45 := fun (q31 : ShelfModel.Stage) => have q43 := (fun (q32 : ShelfModel.Sample → Alphabet) (q33 : Rep q31 s q32) => have q41 := (fun (q34 : Reidx q31) (q35 : (i : ShelfModel.Sample) → Alphabet.Store (q32 (q34.run i)))
        (q36 : Rep q34.stage x q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q32 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q33 q34) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.2) (stores s) _ x _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q37 :); have q40 := (@Transfer.Prog.fits q34.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Store ρ.2) (fun ρ => Alphabet.Owner ρ.1.2) (fun ρ => ρ.2.owner) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2) (stores s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) x) (owners s) (fun i => ⟨⟨PUnit.unit, q32 (q34.run i)⟩, q35 i⟩) q38 q39 :); (Transfer.doneBase q34.stage _ q40 :) :); (Transfer.discharge _ _
        (stores s) _ _ (@Transfer.Prog.rep_readType q31 _ _ _ _ (@Transfer.Prog.models_push q31 (PUnit.{1}) _ _ _ s _ q32 (@Transfer.Prog.models_empty q31) q33)) q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Alphabet) q43 :)
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q57 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q55 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q6.run i))) (q8 : Rep q6.stage x q7) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@clk._proof_1 s d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ _ q24 (@Rep.reidx q1 _ _ d q4 q5 q6)) :);
        have q26 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (clk d) (fun i =>
        ⟨PUnit.unit, q2 (q6.run i)⟩) (fun i => Alphabet.tick (q4 (q6.run i))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ x _ q7 q26 q8 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.fn._proof_1 s (clk d) x) _ q27 :); have q29 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2) (stores s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) (Socket.fn (clk d) x) (fun i => ⟨PUnit.unit, q2 (q6.run i)⟩) (fun i => DFunLike.coe (Alphabet.tick (q4 (q6.run i))) (q7 i)) q24 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q23) _ q29 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.2) (stores s) _ x _ q7 q24 q8 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q46 :);
        have q48 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Store.owner x)
        (fun i => ⟨PUnit.unit, q2 (q6.run i)⟩) (fun i => (q7 i).owner) q24 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q6.run i)) q48 (Rep.reidx q5 q6) :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.tick._proof_1 s (Store.owner x) d) _ q49 :); have q51 := (Transfer.tr_eq _ _ (Store.owner (Socket.fn (clk d) x)) (Owner.tick (Store.owner x) d) _ _ q30 q50 :); have q53 := (fun
        (q52 : ShelfModel.Sample) => @q0 (q2 (q6.run q52)) (q4 (q6.run q52)) (q7 q52) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q51 q53) :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q59 :)
      exact Transfer.doneClose _ _ q61); clear s clk_owner x d; intro s d x); rfl

namespace Owner
variable (j : Owner s)

def time : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).time) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2))
  (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i)))
                        (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                        have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q8
                        (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                        (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q12 :)
                      exact Transfer.doneClose _ _ q14))
def level : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).level) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2))
  (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i)))
                         (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.level) _ (fixed ℕ) _ q8
                         (@Transfer.tr_std q4.stage Type ℕ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                         (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q12 :)
                       exact Transfer.doneClose _ _ q14))
def nonce : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).nonce) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2))
  (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i)))
                         (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.nonce) _ (fixed ℕ) _ q8
                         (@Transfer.tr_std q4.stage Type ℕ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                         (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q12 :)
                       exact Transfer.doneClose _ _ q14))
def socket : Socket s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) (fun ρ => Alphabet.Socket (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Owner.socket (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2)) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (sockets s) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2
                                (q4.run i))) (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q7 :);
                                have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.Owner.socket ρ.2) (Transfer.Prog.push
                                ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (sockets s) (fun i => ⟨⟨PUnit.unit, q2
                                (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                              exact Transfer.doneClose _ _ q15))

@[simp] theorem socket_owner (x) : (j.socket x).owner = j := by (suffices q0 : ∀ {s : Alphabet} (j : Alphabet.Owner s) (x : Alphabet.Store s), (DFunLike.coe (Alphabet.Owner.socket j) x).owner = j from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q24 := fun (q10 : ShelfModel.Stage) => have q22 := (fun (q11 : ShelfModel.Sample → Alphabet) (q12 : Rep q10 s q11) => have q20 := (fun (q13 : Reidx q10)
                                                                      (q14 : (i : ShelfModel.Sample) → Alphabet.Store (q11 (q13.run i))) (q15 : Rep q13.stage (Socket.fn (socket j) x) q14) => have q16 := (Transfer.Prog.models_push _
                                                                      (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
                                                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.2) (stores s) _ (Socket.fn (socket j) x) _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _
                                                                      (fun ρ => Alphabet.Owner ρ.2) _ _ q16 :); have q19 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Store ρ.2) (fun ρ =>
                                                                      Alphabet.Owner ρ.1.2) (fun ρ => ρ.2.owner) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2) (stores s)
                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.fn (socket j) x)) (owners s) (fun i => ⟨⟨PUnit.unit, q11
                                                                      (q13.run i)⟩, q14 i⟩) q17 q18 :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _ (stores s) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _
                                                                      (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ s _ q11 (@Transfer.Prog.models_empty q10) q12)) q20 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Alphabet) q22 :)
                                                                    have q40 := fun (q26 : ShelfModel.Stage) => have q38 := (fun (q27 : ShelfModel.Sample → Alphabet) (q28 : Rep q26 s q27) => have q36 := (fun (q29 : Reidx q26)
                                                                      (q30 : (i : ShelfModel.Sample) → Alphabet.Owner (q27 (q29.run i))) (q31 : Rep q29.stage j q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                      (fixed Alphabet) _ s _ (fun i => q27 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q28 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Alphabet.Owner ρ.2) (owners s) _ j _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q32 :);
                                                                      have q35 := (@Transfer.Prog.fits q29.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.Owner.socket ρ.2)
                                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                      (fixed Alphabet) Transfer.Prog.empty s) j) (sockets s) (fun i => ⟨⟨PUnit.unit, q27 (q29.run i)⟩, q30 i⟩) q33 q34 :); (Transfer.doneBase q29.stage _ q35 :) :);
                                                                      (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 (PUnit.{1}) _ _ _ s _ q27
                                                                      (@Transfer.Prog.models_empty q26) q28)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 2) Alphabet) q38 :)
                                                                    have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q54 := (fun (q4 : Reidx q1)
                                                                      (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i))) (q6 : Rep q4.stage j q5) => have q52 := (fun (q7 : Reidx q4.stage)
                                                                      (q8 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage x q8) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                      (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                                                      have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q25 (@Rep.reidx _ _ _ j q5 q6 q7)) :);
                                                                      have q42 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                      (fixed Alphabet) Transfer.Prog.empty s) (socket j) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run i))⟩) (fun i => Alphabet.Owner.socket (q5 (q7.run i))) q25 q41 :);
                                                                      have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ x _ q8 q42 q9 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                      (@Socket.fn._proof_1 s (socket j) x) _ q43 :); have q45 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Store ρ.2) (stores s)
                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Socket.fn (socket j) x) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run i))⟩)
                                                                      (fun i => DFunLike.coe (Alphabet.Owner.socket (q5 (q7.run i))) (q8 i)) q25 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q45 :);
                                                                      have q47 := (Transfer.tr_eq _ _ (Store.owner (Socket.fn (socket j) x)) _ _ _ q46 (Rep.reidx q6 q7) :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                                      (q7.run q48))) (q5 (q7.run q48)) (q8 q48) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (stores s) _ _
                                                                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q52 :) :);
                                                                      (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                      (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q56 :)
                                                                    exact Transfer.doneClose _ _ q58); clear s j socket_owner x; intro s j x); rfl

def readout : Message s := @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) (fun ρ => Alphabet.Message (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) =>
  @Function.invFun (Alphabet.Message (delta% (delta% ρ.1).2)) (Alphabet.Fund (delta% (delta% ρ.1).2)) (((fun hpb0 => (by
                               (set_option backward.isDefEq.respectTransparency false in
                                exact @instNonemptyOfInhabited (Alphabet.Message hpb0.fst.snd) Alphabet.instInhabitedMessage))) : ∀ (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)), Nonempty (Alphabet.Message (delta% (delta% ρ.1).2))) ρ) (DFunLike.coe (Alphabet.messageCode (delta% (delta% ρ.1).2))) (delta% ρ.2).handle) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2)) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (messages s) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2
                                  (q4.run i))) (q6 : Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                  (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Message ρ.2) _ _ q7 :);
                                  have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Message ρ.1.2) (fun ρ => Function.invFun (DFunLike.coe
                                  (Alphabet.messageCode ρ.1.2)) ρ.2.handle) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                  (fixed Alphabet) Transfer.Prog.empty s) j) (messages s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (owners s) _ _
                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                                exact Transfer.doneClose _ _ q15))

@[simp] theorem time_tick (d) : (j.tick d).time = d + j.time := by (suffices q0 : ∀ {s : Alphabet} (j : Alphabet.Owner s) (d : ℝ), (Alphabet.Owner.tick j d).time = d + j.time from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       have q22 := fun (q9 : ShelfModel.Stage) => have q20 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q18 := (fun (q12 : Reidx q9)
                                                                         (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i))) (q14 : Rep q12.stage (tick j d) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                         (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Alphabet.Owner ρ.2) (owners s) _ (tick j d) _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q16
                                                                         (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q17 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _
                                                                         (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q18 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q20 :)
                                                                       have q43 := fun (q30 : ShelfModel.Stage) => have q41 := (fun (q31 : ShelfModel.Sample → Alphabet) (q32 : Rep q30 s q31) => have q39 := (fun (q33 : Reidx q30)
                                                                         (q34 : (i : ShelfModel.Sample) → Alphabet.Owner (q31 (q33.run i))) (q35 : Rep q33.stage j q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                         (fixed Alphabet) _ s _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Alphabet.Owner ρ.2) (owners s) _ j _ q34 q36 q35 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q37
                                                                         (@Transfer.tr_std q33.stage Type ℝ) :); (Transfer.doneBase q33.stage _ q38 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _
                                                                         (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ s _ q31 (@Transfer.Prog.models_empty q30) q32)) q39 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Alphabet) q41 :)
                                                                       have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q53 := (fun (q4 : Reidx q1)
                                                                         (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i))) (q6 : Rep q4.stage j q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                         (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Alphabet.Owner ρ.2) (owners s) _ j _ q5 q23 q6 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q24 :); have q51 := (fun
                                                                         (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q24 q8 :);
                                                                         have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 s j d) _ q25 :); have q27 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                         Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (tick j d) (fun i => ⟨PUnit.unit, q2
                                                                         (q4.run i)⟩) (fun i => Alphabet.Owner.tick (q5 i) (q7 i)) q23 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q27 :);
                                                                         have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q45 := (Transfer.Prog.models_push _
                                                                         (fun ρ => ℝ) (fixed ℝ) _ (time j) _ (fun i => (q5 i).time) q29 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd d
                                                                         (time j)) _ q45 :); have q47 := (Transfer.tr_eq _ _ (time (tick j d)) _ _ _ q28 q46 :); have q49 := (fun (q48 : ShelfModel.Sample) => @q0 (q2 (q4.run q48)) (q5 q48)
                                                                         (q7 q48) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q47 q49) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q51 :) :);
                                                                         (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                         (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q55 :)
                                                                       exact Transfer.doneClose _ _ q57); clear s j time_tick d; intro s j d); rfl
@[simp] theorem level_tick (d) : (j.tick d).level = j.level := by (suffices q0 : ∀ {s : Alphabet} (j : Alphabet.Owner s) (d : ℝ), (Alphabet.Owner.tick j d).level = j.level from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q22 := fun (q9 : ShelfModel.Stage) => have q20 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q18 := (fun (q12 : Reidx q9)
                                                                        (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i))) (q14 : Rep q12.stage (tick j d) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                        (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Alphabet.Owner ρ.2) (owners s) _ (tick j d) _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.level) _ (fixed ℕ) _ q16
                                                                        (@Transfer.tr_std q12.stage Type ℕ) :); (Transfer.doneBase q12.stage _ q17 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _
                                                                        (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q18 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q20 :)
                                                                      have q42 := fun (q29 : ShelfModel.Stage) => have q40 := (fun (q30 : ShelfModel.Sample → Alphabet) (q31 : Rep q29 s q30) => have q38 := (fun (q32 : Reidx q29)
                                                                        (q33 : (i : ShelfModel.Sample) → Alphabet.Owner (q30 (q32.run i))) (q34 : Rep q32.stage j q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                        (fixed Alphabet) _ s _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Alphabet.Owner ρ.2) (owners s) _ j _ q33 q35 q34 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.level) _ (fixed ℕ) _ q36
                                                                        (@Transfer.tr_std q32.stage Type ℕ) :); (Transfer.doneBase q32.stage _ q37 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _
                                                                        (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ s _ q30 (@Transfer.Prog.models_empty q29) q31)) q38 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Alphabet) q40 :)
                                                                      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q50 := (fun (q4 : Reidx q1)
                                                                        (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i))) (q6 : Rep q4.stage j q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                        (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Alphabet.Owner ρ.2) (owners s) _ j _ q5 q23 q6 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q24 :); have q48 := (fun
                                                                        (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q24 q8 :);
                                                                        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 s j d) _ q25 :); have q27 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                        Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (tick j d) (fun i => ⟨PUnit.unit, q2
                                                                        (q4.run i)⟩) (fun i => Alphabet.Owner.tick (q5 i) (q7 i)) q23 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q27 :);
                                                                        have q44 := (Transfer.tr_eq _ _ (level (tick j d)) (level j) _ _ q28 q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => @q0 (q2 (q4.run q45)) (q5 q45) (q7 q45) :);
                                                                        (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q44 q46) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q48 :) :);
                                                                        (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                        (@Transfer.Prog.models_empty q1) q3)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q52 :)
                                                                      exact Transfer.doneClose _ _ q54); clear s j level_tick d; intro s j d); rfl
@[simp] theorem readout_tick (d) : (j.tick d).readout = j.readout := by (suffices q0 : ∀ {x4 : Alphabet}, ∀ (x5 : Alphabet.Owner x4), ∀ (x6 : ℝ), @Eq (Alphabet.Message x4) (@Function.invFun (Alphabet.Message x4) (Alphabet.Fund x4)
                                                                           (readout._proof_1 ⟨⟨PUnit.unit, x4⟩, Alphabet.Owner.tick x5 x6⟩) (DFunLike.coe (Alphabet.messageCode x4)) ((Alphabet.Owner.tick x5 x6).handle)) (@Function.invFun
                                                                           (Alphabet.Message x4) (Alphabet.Fund x4) (readout._proof_1 ⟨⟨PUnit.unit, x4⟩, x5⟩) (DFunLike.coe (Alphabet.messageCode x4)) x5.handle) from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q19 := (fun (q12 : Reidx q9)
                                                                              (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i))) (q14 : Rep q12.stage (tick j d) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Alphabet) (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
                                                                              have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ (tick j d) _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _
                                                                              (fun ρ => Alphabet.Message ρ.2) _ _ q15 :); have q18 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ =>
                                                                              Alphabet.Message ρ.1.2) (fun ρ => Function.invFun (DFunLike.coe (Alphabet.messageCode ρ.1.2)) ρ.2.handle) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
                                                                              (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (tick j d)) (messages s)
                                                                              (fun i => ⟨⟨PUnit.unit, q10 (q12.run i)⟩, q13 i⟩) q16 q17 :); (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ (owners s) _ _
                                                                              (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q19 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q21 :)
                                                                            have q44 := fun (q30 : ShelfModel.Stage) => have q42 := (fun (q31 : ShelfModel.Sample → Alphabet) (q32 : Rep q30 s q31) => have q40 := (fun (q33 : Reidx q30)
                                                                              (q34 : (i : ShelfModel.Sample) → Alphabet.Owner (q31 (q33.run i))) (q35 : Rep q33.stage j q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                              (fixed Alphabet) _ s _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q37 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Message ρ.2) _ _ q36 :);
                                                                              have q39 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Message ρ.1.2) (fun ρ => Function.invFun
                                                                              (DFunLike.coe (Alphabet.messageCode ρ.1.2)) ρ.2.handle) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s)
                                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (messages s) (fun i => ⟨⟨PUnit.unit, q31
                                                                              (q33.run i)⟩, q34 i⟩) q37 q38 :); (Transfer.doneBase q33.stage _ q39 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _
                                                                              (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ s _ q31 (@Transfer.Prog.models_empty q30) q32)) q40 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Alphabet) q42 :)
                                                                            have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q52 := (fun (q4 : Reidx q1)
                                                                              (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i))) (q6 : Rep q4.stage j q5) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                              (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Alphabet.Owner ρ.2) (owners s) _ j _ q5 q24 q6 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q25 :); have q50 := (fun
                                                                              (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q25 q8 :);
                                                                              have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 s j d) _ q26 :); have q28 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet)
                                                                              (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (tick j d) (fun i =>
                                                                              ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Alphabet.Owner.tick (q5 i) (q7 i)) q24 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (Transfer.doneClose _ _ q23) _ q28 :); have q46 := (Transfer.tr_eq _ _ (readout (tick j d)) (readout j) _ _ q29 q45 :); have q48 := (fun
                                                                              (q47 : ShelfModel.Sample) => @q0 (q2 (q4.run q47)) (q5 q47) (q7 q47) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q46 q48) :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q50 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                              (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q52 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q54 :)
                                                                            exact Transfer.doneClose _ _ q56); clear s j readout_tick d; intro s j d); rfl

end Owner

def Board.nextLevel (D : Board s) : ℕˢ :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Owner (delta% ρ.2))) (fun ρ => ℕ) (fun ρ => Finset.sup (delta% ρ.2) Alphabet.Owner.level + 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset
    (Alphabet.Owner (delta% ρ.2))) (HFinset (owners s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) D) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _
         (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q14 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Owner (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
         (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset (owners s)) _ D _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
         Finset.sup ρ.2 Alphabet.Owner.level + 1) _ (fixed ℕ) _ q12 (@Transfer.tr_std q8.stage Type ℕ) :); (Transfer.doneBase q8.stage _ q13 :) :); (Transfer.discharge _ _ (HFinset (owners s)) _ _ q7 q14 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q16 :)
       exact Transfer.doneClose _ _ q18))

theorem Board.level_lt {D : Board s} {j : Owner s} (m : j ∈ D) :
    j.level < D.nextLevel := by
  (suffices q0 : ∀ {s : Alphabet} {D : Finset (Alphabet.Owner s)} {j : Alphabet.Owner s}, j ∈ D → j.level < Finset.sup D Alphabet.Owner.level + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := owners s
      have q36 := fun (q23 : ShelfModel.Stage) => have q34 := (fun (q24 : ShelfModel.Sample → Alphabet) (q25 : Rep q23 s q24) => have q32 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → Alphabet.Owner (q24 (q26.run i)))
        (q28 : Rep q26.stage j q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q4 _ j _ q27 q29 q28 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.level) _ (fixed ℕ) _ q30 (@Transfer.tr_std q26.stage Type ℕ) :);
        (Transfer.doneBase q26.stage _ q31 :) :); (Transfer.discharge _ _ q4 _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23 (PUnit.{1}) _ _ _ s _ q24 (@Transfer.Prog.models_empty q23) q25)) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Alphabet) q34 :)
      have q55 := fun (q39 : ShelfModel.Stage) => have q53 := (fun (q40 : ShelfModel.Sample → Alphabet) (q41 : Rep q39 s q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
        Alphabet.Owner (q40 i)) (@Transfer.Prog.models_empty q39) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q44 :); have q52 := (fun (q46 : Reidx q39) (q47 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q40 (q46.run i)))) (q48 : Rep q46.stage D q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q40 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q41 q46) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset q4) _ D _ q47 q49 q48 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.sup ρ.2 Alphabet.Owner.level + 1) _ (fixed ℕ) _ q50
        (@Transfer.tr_std q46.stage Type ℕ) :); (Transfer.doneBase q46.stage _ q51 :) :); (Transfer.discharge _ _ (HFinset q4) _ _ q45 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 2) Alphabet) q53 :)
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i =>
        Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q64 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2
        (q9.run i)))) (q11 : Rep q9.stage D q10) => have q62 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q9.run (q12.run i)))) (q14 : Rep q12.stage j q13) => have q15 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Owner ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Owner (q2 (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q4) _ D _ (fun i => q10 (q12.run i)) q17 (Rep.reidx q11 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ j _ q13 q18 q14 :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q19 :); have q61 := (fun (q21 : Reidx q12.stage) (q22 : ∀ (i : ShelfModel.Sample), q13 (q21.run i) ∈ q10 (q12.run (q21.run i))) =>
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ (@Transfer.Prog.models_push _ _ _ q4 _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q21.stage)
        (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q21)) (@Rep.reidx _ q4 _ j q13 q14 q21)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Owner.level j) _ (fun i => (q13 (q21.run i)).level)
        (@Transfer.Prog.models_empty q21.stage) q37 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ (@Transfer.Prog.models_push _ _ _ _ _ D _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q3 q9) q12) q21)) (@Rep.reidx _ _ _ D _ (Rep.reidx q11 q12) q21)) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (nextLevel D) _ (fun i => Finset.sup (q10 (q12.run (q21.run i))) Alphabet.Owner.level + 1) q38 q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q57 :); have q60 := (Transfer.finish _ _ q58 (fun
        (q59 : ShelfModel.Sample) => q0 (q22 q59)) :); (Transfer.doneBase q21.stage _ q60 :) :); (Transfer.dischargeProof _ _ _ m _ q20 q61 :) :); (Transfer.discharge _ _ q4 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q9))) q62 :) :); (Transfer.discharge _ _ (HFinset q4) _ _ q8 q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q65 :)
      exact Transfer.doneClose _ _ q67); clear s level_lt D j m; intro s D j m); exact Nat.lt_succ_of_le (Finset.le_sup (f := Alphabet.Owner.level) m)

namespace Message

variable (m : Message s) (n : ℕˢ)

def parents : Board s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message (delta% ρ.2)) (fun ρ => Alphabet.Board (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2).parents) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message (delta% ρ.2)) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) (HFinset (owners s)) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Message (q2
                                (q4.run i))) (q6 : Rep q4.stage m q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 (q4.run i)))
                                (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ s q2 q3 q4))) :);
                                have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i))
                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q5 q9 q6 :); have q11 := (@Transfer.Prog.fits q4.stage
                                ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Board ρ.1.2) (fun ρ => ρ.2.parents) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) (HFinset (owners s)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q8 :);
                                (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                (@Transfer.Prog.models_empty q1) q3)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q14 :)
                              exact Transfer.doneClose _ _ q16))
def job (f : Socket s) : Guard s := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message (delta% ρ.2)) × Alphabet.Socket (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Guard (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Alphabet.Message.job (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message (delta% ρ.2)) (fun ρ => Alphabet.Socket (delta% (delta% ρ.1).2)) (sockets s) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message (delta% ρ.2)) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) f) (HFinset (claims s)) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Message
                                           (q2 (q4.run i))) (q6 : Rep q4.stage m q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Alphabet.Socket (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage f q8) =>
                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Alphabet.Socket ρ.1.2) (sockets s) _ f _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Message.job ρ.1.2 ρ.2) _ (HFinset (claims s)) _ q12
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q10))) :);
                                           (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.discharge _ _ (sockets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                           (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q14 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                           (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q18 :)
                                         exact Transfer.doneClose _ _ q20))

/-- Spawn an owner with given contents, at time zero. -/
def birth : Owner s :=
  let l := m.parents.nextLevel
  (Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message (delta% ρ.2)) × ℕ) (fun ρ => Alphabet.Owner (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
     { time := 0, level := Finset.sup (delta% (delta% ρ.1).2).parents Alphabet.Owner.level + 1, nonce := (delta% ρ.2), handle := DFunLike.coe (Alphabet.messageCode (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) })
     (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message (delta% ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message (delta% ρ.2)) (messages s)
     (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) n) (owners s) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Message (q2 (q4.run i)))
         (q6 : Rep q4.stage m q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q5 q9 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q9 :); have q14 := (fun
         (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage n q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7 q10 q8 :); have q13 := (@Transfer.Prog.fits q4.stage
         ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) × ℕ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ =>
         { time := 0, level := Finset.sup ρ.1.2.parents Alphabet.Owner.level + 1, nonce := ρ.2, handle := DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2)
         (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) n) (owners s)
         (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩, q7 i⟩) q11 q12 :); (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q14 :) :); (Transfer.discharge _ _ (messages s) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q18 :)
       exact Transfer.doneClose _ _ q20)))

@[simp] theorem time_birth : (m.birth n).time = 0 := by (suffices q0 : ∀ {s : Alphabet} (m : Alphabet.Message s) (n : ℕ), Alphabet.Owner.time
                                                           (s := s) { time := OfNat.ofNat (nat_lit 0), level := Finset.sup m.parents Alphabet.Owner.level + OfNat.ofNat (nat_lit 1), nonce := n, handle := DFunLike.coe (β := fun
                                                                        (x : Alphabet.Message s) => Alphabet.Fund s) (Alphabet.messageCode s) m : Alphabet.Owner s } = OfNat.ofNat (nat_lit 0) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q22 := fun (q9 : ShelfModel.Stage) => have q20 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q18 := (fun (q12 : Reidx q9)
                                                              (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i))) (q14 : Rep q12.stage (birth m n) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                              (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Alphabet.Owner ρ.2) (owners s) _ (birth m n) _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.time) _ (fixed ℝ) _ q16
                                                              (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q17 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _
                                                              (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q18 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q20 :)
                                                            have q43 := fun (q24 : ShelfModel.Stage) => have q41 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q24 s q25) => have q39 := (fun (q27 : Reidx q24)
                                                              (q28 : (i : ShelfModel.Sample) → Alphabet.Message (q25 (q27.run i))) (q29 : Rep q27.stage m q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                              (fixed Alphabet) _ s _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Alphabet.Message ρ.2) (messages s) _ m _ q28 q32 q29 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q32 :); have q37 := (fun
                                                              (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q27.stage n q30) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q30 q33 q31 :);
                                                              have q36 := (@Transfer.Prog.fits q27.stage ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) × ℕ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ =>
                                                              { time := 0, level := Finset.sup ρ.1.2.parents Alphabet.Owner.level + 1, nonce := ρ.2, handle := DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }) (Transfer.Prog.push
                                                              ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) n) (owners s) (fun i => ⟨⟨⟨PUnit.unit, q25 (q27.run i)⟩, q28 i⟩, q30 i⟩) q34 q35 :);
                                                              (Transfer.doneBase q27.stage _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q37 :) :); (Transfer.discharge _ _ (messages s) _ _
                                                              (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ s _ q25 (@Transfer.Prog.models_empty q24) q26)) q39 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Alphabet) q41 :)
                                                            have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q55 := (fun (q4 : Reidx q1)
                                                              (q5 : (i : ShelfModel.Sample) → Alphabet.Message (q2 (q4.run i))) (q6 : Rep q4.stage m q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                              (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2)
                                                              (messages s) _ m _ q5 q23 q6 :); have q53 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage n q7) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ n _ q7 q44 q8 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q45 :); have q47 := (@Transfer.Prog.models_push q4.stage
                                                              ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (birth m n)
                                                              (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => { time := 0, level := Finset.sup (q5 i).parents Alphabet.Owner.level + 1, nonce := q7 i, handle := DFunLike.coe
                                                                                                                   (Alphabet.messageCode (q2 (q4.run i))) (q5 i) }) q23 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (Transfer.doneClose _ _ q22) _ q47 :); have q49 := (Transfer.tr_eq _ _ (Owner.time (birth m n)) _ _ _ q48 (@Transfer.tr_std q4.stage ℝ 0) :); have q51 := (fun
                                                              (q50 : ShelfModel.Sample) => @q0 (q2 (q4.run q50)) (q5 q50) (q7 q50) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                              (@Transfer.tr_std q4.stage Type ℕ) q53 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                              (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q57 :)
                                                            exact Transfer.doneClose _ _ q59); clear s m n time_birth; intro s m n); rfl
@[simp] theorem level_birth : (m.birth n).level = m.parents.nextLevel := by (suffices q0 : ∀ {s : Alphabet} (m : Alphabet.Message s) (n : ℕ), Alphabet.Owner.level
                                                                               (s := s) { time := OfNat.ofNat (nat_lit 0), level := Finset.sup m.parents Alphabet.Owner.level + OfNat.ofNat (nat_lit 1), nonce := n, handle := DFunLike.coe
                                                                                            (β := fun (x : Alphabet.Message s) => Alphabet.Fund s)
                                                                                            (Alphabet.messageCode s) m : Alphabet.Owner s } = Finset.sup m.parents Alphabet.Owner.level + OfNat.ofNat (nat_lit 1) from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                let q15 := owners s
                                                                                have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q19 := (fun (q12 : Reidx q9)
                                                                                  (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i))) (q14 : Rep q12.stage (birth m n) q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Alphabet) (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
                                                                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q15 _ (birth m n) _ q13 q16 q14 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℕ)
                                                                                  (fun ρ => ρ.2.level) _ (fixed ℕ) _ q17 (@Transfer.tr_std q12.stage Type ℕ) :); (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ q15 _ _
                                                                                  (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q19 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q21 :)
                                                                                have q44 := fun (q25 : ShelfModel.Stage) => have q42 := (fun (q26 : ShelfModel.Sample → Alphabet) (q27 : Rep q25 s q26) => have q40 := (fun (q28 : Reidx q25)
                                                                                  (q29 : (i : ShelfModel.Sample) → Alphabet.Message (q26 (q28.run i))) (q30 : Rep q28.stage m q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Alphabet) (fixed Alphabet) _ s _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :);
                                                                                  have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q29 q33 q30 :); have q36 := (Transfer.Prog.rep_readType _
                                                                                  (fun ρ => Alphabet.Owner ρ.2) _ _ q33 :); have q38 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28.stage n q31) =>
                                                                                  have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q31 q34 q32 :); have q37 := (@Transfer.Prog.fits q28.stage
                                                                                  ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) × ℕ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ =>
                                                                                  { time := 0, level := Finset.sup ρ.1.2.parents Alphabet.Owner.level + 1, nonce := ρ.2, handle := DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 })
                                                                                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
                                                                                  (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) n) q15 (fun i =>
                                                                                  ⟨⟨⟨PUnit.unit, q26 (q28.run i)⟩, q29 i⟩, q31 i⟩) q35 q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                  (@Transfer.tr_std q28.stage Type ℕ) q38 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _
                                                                                  (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ s _ q26 (@Transfer.Prog.models_empty q25) q27)) q40 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Alphabet) q42 :)
                                                                                have q66 := fun (q50 : ShelfModel.Stage) => have q64 := (fun (q51 : ShelfModel.Sample → Alphabet) (q52 : Rep q50 s q51) =>
                                                                                  have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q51 (@Transfer.Prog.models_empty q50) q52 :);
                                                                                  have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                                                  (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Owner (q51 i)) (@Transfer.Prog.models_empty q50) q54 :); have q56 := (Transfer.Prog.rep_readType _
                                                                                  (fun ρ => Finset ρ.2) _ _ q55 :); have q63 := (fun (q57 : Reidx q50) (q58 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q51 (q57.run i))))
                                                                                  (q59 : Rep q57.stage (parents m) q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q51 (q57.run i))
                                                                                  (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q52 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.2))
                                                                                  (HFinset q15) _ (parents m) _ q58 q60 q59 :); have q62 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.sup ρ.2 Alphabet.Owner.level + 1) _
                                                                                  (fixed ℕ) _ q61 (@Transfer.tr_std q57.stage Type ℕ) :); (Transfer.doneBase q57.stage _ q62 :) :); (Transfer.discharge _ _ (HFinset q15) _ _ q56 q63 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 2) Alphabet) q64 :)
                                                                                have q82 := fun (q67 : ShelfModel.Stage) => have q80 := (fun (q68 : ShelfModel.Sample → Alphabet) (q69 : Rep q67 s q68) => have q78 := (fun (q70 : Reidx q67)
                                                                                  (q71 : (i : ShelfModel.Sample) → Alphabet.Message (q68 (q70.run i))) (q72 : Rep q70.stage m q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                                                  (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Alphabet.Owner (q68 (q70.run i))) (@Transfer.Prog.models_empty q70.stage)
                                                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q70.stage)
                                                                                  (@Rep.reidx q67 _ _ s q68 q69 q70))) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q68 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q69 q70) :);
                                                                                  have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q71 q75 q72 :); have q77 := (@Transfer.Prog.fits q70.stage
                                                                                  ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Board ρ.1.2) (fun ρ => ρ.2.parents) (Transfer.Prog.push
                                                                                  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                                  (fixed Alphabet) Transfer.Prog.empty s) m) (HFinset q15) (fun i => ⟨⟨PUnit.unit, q68 (q70.run i)⟩, q71 i⟩) q76 q74 :);
                                                                                  (Transfer.doneBase q70.stage _ q77 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q67 _ _ _ _ (@Transfer.Prog.models_push q67
                                                                                  (PUnit.{1}) _ _ _ s _ q68 (@Transfer.Prog.models_empty q67) q69)) q78 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Alphabet) q80 :)
                                                                                have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q92 := (fun (q4 : Reidx q1)
                                                                                  (q5 : (i : ShelfModel.Sample) → Alphabet.Message (q2 (q4.run i))) (q6 : Rep q4.stage m q5) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                                  (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q45 := (Transfer.Prog.models_push _
                                                                                  (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q5 q24 q6 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q45 :);
                                                                                  have q84 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Owner ρ.2)) (HFinset q15)
                                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (parents m) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
                                                                                  (q5 i).parents) q24 q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ q84 :); have q90 := (fun (q7 : ShelfModel.Sample → ℕ)
                                                                                  (q8 : Rep q4.stage n q7) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7 q45 q8 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (Transfer.doneClose _ _ q44) _ q46 :); have q48 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q15
                                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (birth m n) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
                                                                                  { time := 0, level := Finset.sup (q5 i).parents Alphabet.Owner.level + 1, nonce := q7 i, handle := DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))
                                                                                      (q5 i) }) q24 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q48 :); have q86 := (Transfer.tr_eq _ _ (Owner.level
                                                                                  (birth m n)) (Board.nextLevel (parents m)) _ _ q49 q85 :); have q88 := (fun (q87 : ShelfModel.Sample) => @q0 (q2 (q4.run q87)) (q5 q87) (q7 q87) :);
                                                                                  (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q86 q88) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q90 :) :);
                                                                                  (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                                  (@Transfer.Prog.models_empty q1) q3)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q94 :)
                                                                                exact Transfer.doneClose _ _ q96); clear s m n level_birth; intro s m n); rfl
@[simp] theorem nonce_birth : (m.birth n).nonce = n := by (suffices q0 : ∀ {s : Alphabet} (m : Alphabet.Message s) (n : ℕ), Alphabet.Owner.nonce
                                                             (s := s) { time := OfNat.ofNat (nat_lit 0), level := Finset.sup m.parents Alphabet.Owner.level + OfNat.ofNat (nat_lit 1), nonce := n, handle := DFunLike.coe (β := fun
                                                                          (x : Alphabet.Message s) => Alphabet.Fund s) (Alphabet.messageCode s) m : Alphabet.Owner s } = n from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              have q22 := fun (q9 : ShelfModel.Stage) => have q20 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q18 := (fun (q12 : Reidx q9)
                                                                (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i))) (q14 : Rep q12.stage (birth m n) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Alphabet.Owner ρ.2) (owners s) _ (birth m n) _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.nonce) _ (fixed ℕ) _ q16
                                                                (@Transfer.tr_std q12.stage Type ℕ) :); (Transfer.doneBase q12.stage _ q17 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _
                                                                (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q18 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q20 :)
                                                              have q43 := fun (q24 : ShelfModel.Stage) => have q41 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q24 s q25) => have q39 := (fun (q27 : Reidx q24)
                                                                (q28 : (i : ShelfModel.Sample) → Alphabet.Message (q25 (q27.run i))) (q29 : Rep q27.stage m q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                (fixed Alphabet) _ s _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Alphabet.Message ρ.2) (messages s) _ m _ q28 q32 q29 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q32 :); have q37 := (fun
                                                                (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q27.stage n q30) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q30 q33 q31 :);
                                                                have q36 := (@Transfer.Prog.fits q27.stage ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) × ℕ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ =>
                                                                { time := 0, level := Finset.sup ρ.1.2.parents Alphabet.Owner.level + 1, nonce := ρ.2, handle := DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }) (Transfer.Prog.push
                                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s)
                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) n) (owners s) (fun i => ⟨⟨⟨PUnit.unit, q25
                                                                (q27.run i)⟩, q28 i⟩, q30 i⟩) q34 q35 :); (Transfer.doneBase q27.stage _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q37 :) :);
                                                                (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ s _ q25
                                                                (@Transfer.Prog.models_empty q24) q26)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Alphabet) q41 :)
                                                              have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q55 := (fun (q4 : Reidx q1)
                                                                (q5 : (i : ShelfModel.Sample) → Alphabet.Message (q2 (q4.run i))) (q6 : Rep q4.stage m q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Alphabet.Message ρ.2) (messages s) _ m _ q5 q23 q6 :); have q53 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage n q7) => have q45 := (Transfer.Prog.models_push _
                                                                (fun ρ => ℕ) (fixed ℕ) _ n _ q7 q44 q8 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q45 :); have q47 := (@Transfer.Prog.models_push q4.stage
                                                                ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (birth m n)
                                                                (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => { time := 0, level := Finset.sup (q5 i).parents Alphabet.Owner.level + 1, nonce := q7 i, handle := DFunLike.coe
                                                                                                                     (Alphabet.messageCode (q2 (q4.run i))) (q5 i) }) q23 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                (Transfer.doneClose _ _ q22) _ q47 :); have q49 := (Transfer.tr_eq _ _ (Owner.nonce (birth m n)) _ _ _ q48 q8 :); have q51 := (fun (q50 : ShelfModel.Sample) => @q0 (q2
                                                                (q4.run q50)) (q5 q50) (q7 q50) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q4.stage Type ℕ) q53 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q57 :)
                                                              exact Transfer.doneClose _ _ q59); clear s m n nonce_birth; intro s m n); rfl
@[simp] theorem readout_birth : (m.birth n).readout = m := by
  (suffices q0 : ∀ {x4 : Alphabet}, ∀ (x5 : Alphabet.Message x4), ∀ (x6 : ℕ), @Eq (Alphabet.Message x4) (@Function.invFun (Alphabet.Message x4) (Alphabet.Fund x4) (Owner.readout._proof_1
     ⟨⟨PUnit.unit, x4⟩, { time := 0, level := Finset.sup x5.parents Alphabet.Owner.level + 1, nonce := x6, handle := DFunLike.coe (Alphabet.messageCode x4) x5 }⟩) (DFunLike.coe (Alphabet.messageCode x4)) (@Alphabet.Owner.handle x4
     ({ time := 0, level := Finset.sup x5.parents Alphabet.Owner.level + 1, nonce := x6, handle := DFunLike.coe (Alphabet.messageCode x4) x5 }))) x5 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q19 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Alphabet.Owner (q10 (q12.run i)))
        (q14 : Rep q12.stage (birth m n) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ (birth m n) _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Message ρ.2) _ _ q15 :);
        have q18 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Message ρ.1.2) (fun ρ => Function.invFun (DFunLike.coe (Alphabet.messageCode ρ.1.2)) ρ.2.handle)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (birth m n)) (messages s) (fun i =>
        ⟨⟨PUnit.unit, q10 (q12.run i)⟩, q13 i⟩) q16 q17 :); (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ s _ q10
        (@Transfer.Prog.models_empty q9) q11)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q21 :)
      have q44 := fun (q25 : ShelfModel.Stage) => have q42 := (fun (q26 : ShelfModel.Sample → Alphabet) (q27 : Rep q25 s q26) => have q40 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → Alphabet.Message (q26 (q28.run i)))
        (q30 : Rep q28.stage m q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q29 q33 q30 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q33 :); have q38 := (fun
        (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28.stage n q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q31 q34 q32 :); have q37 := (@Transfer.Prog.fits q28.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) × ℕ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ =>
        { time := 0, level := Finset.sup ρ.1.2.parents Alphabet.Owner.level + 1, nonce := ρ.2, handle := DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2)
        (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) m) n) (owners s)
        (fun i => ⟨⟨⟨PUnit.unit, q26 (q28.run i)⟩, q29 i⟩, q31 i⟩) q35 q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℕ) q38 :) :); (Transfer.discharge _ _
        (messages s) _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ s _ q26 (@Transfer.Prog.models_empty q25) q27)) q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Alphabet) q42 :)
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q56 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Message (q2 (q4.run i)))
        (q6 : Rep q4.stage m q5) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Message ρ.2) (messages s) _ m _ q5 q24 q6 :); have q54 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage n q7) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ n _ q7 q45 q8 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q46 :); have q48 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2)
        (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (birth m n) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
        { time := 0, level := Finset.sup (q5 i).parents Alphabet.Owner.level + 1, nonce := q7 i, handle := DFunLike.coe (Alphabet.messageCode (q2 (q4.run i))) (q5 i) }) q24 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q23) _ q48 :); have q50 := (Transfer.tr_eq _ _ (Owner.readout (birth m n)) _ _ _ q49 q6 :); have q52 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q4.run q51)) (q5 q51) (q7 q51) :);
        (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q54 :) :); (Transfer.discharge _ _ (messages s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q58 :)
      exact Transfer.doneClose _ _ q60); clear s m n readout_birth; intro s m n); exact Function.leftInverse_invFun s.messageCode.injective _

end Message

namespace Owner

variable (j : Owner s)

def parents : Board s :=
  j.readout.parents.tick j.time

def job : Guard s :=
  (j.readout.job (j.tick (-j.time)).socket).tick j.time

theorem parents_tick (d) : (j.tick d).parents = j.parents.tick d := by
  simp [parents,Board.tick_tick]

theorem job_tick (d) : (j.tick d).job = j.job.tick d := by
  simp [job,Guard.tick_tick,tick_tick]

@[simp] theorem parents_birth (m : Message s) (n) : (m.birth n).parents = m.parents := by
  simp [parents]

@[simp] theorem job_birth (m : Message s) (n) :
    (m.birth n).job = m.job (m.birth n).socket := by simp [job]
