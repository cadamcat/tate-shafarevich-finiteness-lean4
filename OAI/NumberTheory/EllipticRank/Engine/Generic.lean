-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Live

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

def blank (g : Guard s) : Message s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim (delta% ρ.2))) (fun ρ => Alphabet.Message (delta% (delta% ρ.1).2)) (fun ρ => {
                                          parents := ∅, guard := (delta% ρ.2) }) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim (delta% ρ.2))) (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) (messages s) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                              (fixed Alphabet) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                              (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Finset ρ.2) _ _ q6 :); have q15 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q8.run i)))) (q10 : Rep q8.stage g q9) =>
                                              have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s)) _ g _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Alphabet.Message ρ.2) _ _ q11 :); have q14 := (@Transfer.Prog.fits q8.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim ρ.2)) (fun ρ => Alphabet.Message ρ.1.2) (fun ρ =>
                                              { parents := ∅, guard := ρ.2 }) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                              (fixed Alphabet) Transfer.Prog.empty s) g) (messages s) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q9 i⟩) q12 q13 :); (Transfer.doneBase q8.stage _ q14 :) :); (Transfer.discharge _ _ (HFinset
                                              (claims s)) _ _ q7 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q17 :)
                                            exact Transfer.doneClose _ _ q19))
def seed (g : Guard s) : Owner s := (blank g).birth 0

/-- Generic solution socket. Owner has no parents; job just the plugged guard. -/
def sample (g : Guard s) : Socket s := (seed g).socket

theorem seed_parents (g : Guard s) : (seed g).parents = ⊥ := by
  rw [seed,Owner.parents_birth]; (suffices q0 : ∀ {x3 : Alphabet}, ∀ (x4 : Finset (Alphabet.Claim x3)), @Eq (Finset (Alphabet.Owner x3)) (@Alphabet.Message.parents x3 ({ parents := ∅, guard := x4 })) ∅ from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q30 := fun (q12 : ShelfModel.Stage) => have q28 := (fun (q13 : ShelfModel.Sample → Alphabet) (q14 : Rep q12 s q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                       (fixed Alphabet) _ s _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _
                                       (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q13 i)) (@Transfer.Prog.models_empty q12) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       Finset ρ.2) _ _ q17 :); have q26 := (fun (q19 : Reidx q12) (q20 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q13 (q19.run i)))) (q21 : Rep q19.stage g q20) =>
                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q13 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q14 q19) :);
                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s)) _ g _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       Alphabet.Message ρ.2) _ _ q22 :); have q25 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim ρ.2)) (fun ρ => Alphabet.Message ρ.1.2) (fun ρ =>
                                       { parents := ∅, guard := ρ.2 }) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                       (fixed Alphabet) Transfer.Prog.empty s) g) (messages s) (fun i => ⟨⟨PUnit.unit, q13 (q19.run i)⟩, q20 i⟩) q23 q24 :); (Transfer.doneBase q19.stage _ q25 :) :); (Transfer.discharge _ _ (HFinset
                                       (claims s)) _ _ q18 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Alphabet) q28 :)
                                     have q35 := @HFinset.instEmptyCollectionEl._proof_1 (owners s)
                                     have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                       (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q41 := (fun
                                       (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q8.run i)))) (q10 : Rep q8.stage g q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                       (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset
                                       (claims s)) _ g _ q9 q11 q10 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q31 :); have q33 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Alphabet)
                                       (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (blank g) (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) (fun i =>
                                       { parents := ∅, guard := q9 i }) q11 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.parents._proof_1 s (blank g)) _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                       (GermKit.U.standard (Type 1)) _ (owners s) _ (fun i => Alphabet.Owner (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q11) :);
                                       have q37 := (Transfer.tr_eq _ _ (Message.parents (blank g)) _ _ _ q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q36) :); have q39 := (fun (q38 : ShelfModel.Sample) => @q0 (q2 (q8.run q38)) (q9 q38) :);
                                       (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q7 q41 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q43 :)
                                     exact Transfer.doneClose _ _ q45); clear s seed_parents g; intro s g); rfl

theorem seed_job (g : Guard s) : (seed g).job = plug (sample g) ▷ g := by
  rw [seed,Owner.job_birth]; (suffices q0 : ∀ {x3 : Alphabet}, ∀ (x4 : Finset (Alphabet.Claim x3)), @Eq (Finset (Alphabet.Claim x3)) (@Alphabet.Message.job x3 ({ parents := ∅, guard := x4 }) (@Alphabet.Owner.socket x3
                                (@Alphabet.Owner.mk x3 0 (@HAdd.hAdd ℕ ℕ ℕ _ (@Finset.sup ℕ (Alphabet.Owner x3) _ _ (@Alphabet.Message.parents x3 ({ parents := ∅, guard := x4 })) Alphabet.Owner.level) 1) (@OfNat.ofNat ℕ
                                (nat_lit 0) Zero.toOfNat0) (DFunLike.coe (Alphabet.messageCode x3) { parents := ∅, guard := x4 })))) (@Alphabet.Op.load x3 (@Alphabet.post x3 (@Alphabet.Owner.socket x3 (@Alphabet.Owner.mk x3 0
                                (@HAdd.hAdd ℕ ℕ ℕ _ (@Finset.sup ℕ (Alphabet.Owner x3) _ _ (@Alphabet.Message.parents x3 ({ parents := ∅, guard := x4 })) Alphabet.Owner.level) 1) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (DFunLike.coe
                                (Alphabet.messageCode x3) { parents := ∅, guard := x4 }))) 0) x4) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 let q11 := Message.birth (blank g) 0
                                 let q12 := Owner.socket q11
                                 have q32 := fun (q14 : ShelfModel.Stage) => have q30 := (fun (q15 : ShelfModel.Sample → Alphabet) (q16 : Rep q14 s q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                   (fixed Alphabet) _ s _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q15 i)) (@Transfer.Prog.models_empty q14) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q19 :);
                                   have q28 := (fun (q21 : Reidx q14) (q22 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q15 (q21.run i)))) (q23 : Rep q21.stage g q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                   (fixed Alphabet) _ s _ (fun i => q15 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q16 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset
                                   (claims s)) _ g _ q22 q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Message ρ.2) _ _ q24 :); have q27 := (@Transfer.Prog.fits q21.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset
                                   (Alphabet.Claim ρ.2)) (fun ρ => Alphabet.Message ρ.1.2) (fun ρ => { parents := ∅, guard := ρ.2 }) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset
                                   (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) g) (messages s) (fun i => ⟨⟨PUnit.unit, q15 (q21.run i)⟩, q22 i⟩) q25 q26 :);
                                   (Transfer.doneBase q21.stage _ q27 :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q20 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Alphabet) q30 :)
                                 have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                   (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q52 := (fun (q8 : Reidx q1)
                                   (q9 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q8.run i)))) (q10 : Rep q8.stage g q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2
                                   (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.2)) (HFinset (claims s)) _ g _ q9 q13 q10 :);
                                   have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2)
                                   (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (blank g) (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) (fun i =>
                                   { parents := ∅, guard := q9 i }) q13 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.birth._proof_1 s (blank g) 0) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q35
                                   (@Transfer.tr_std _ ℕ _)) :); have q37 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                   (fixed Alphabet) Transfer.Prog.empty s) q11 (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) (fun (i : ShelfModel.Sample) =>
                                   { time := OfNat.ofNat (nat_lit 0), level := Finset.sup { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) }.parents Alphabet.Owner.level + OfNat.ofNat (nat_lit 1), nonce := OfNat.ofNat
                                       (nat_lit 0), handle := DFunLike.coe (F := Alphabet.Message (q2 (q8.run i)) ↪ Alphabet.Fund (q2 (q8.run i))) (β := fun (x : Alphabet.Message (q2 (q8.run i))) => Alphabet.Fund (q2 (q8.run i)))
                                       (Alphabet.messageCode (q2 (q8.run i))) { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) } }) q13 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@Owner.socket._proof_1 s q11) _ q37 :); have q39 := (@Transfer.Prog.models_push q8.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s)
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (blank g)) q12
                                   (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, { parents := ∅, guard := q9 i }⟩) (fun (i : ShelfModel.Sample) =>
                                   Alphabet.Owner.socket { time := OfNat.ofNat (nat_lit 0), level := Finset.sup { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) }.parents Alphabet.Owner.level + OfNat.ofNat
                                                             (nat_lit 1), nonce := OfNat.ofNat (nat_lit 0), handle := DFunLike.coe (F := Alphabet.Message (q2 (q8.run i)) ↪ Alphabet.Fund (q2 (q8.run i))) (β := fun (x : Alphabet.Message (q2
                                                             (q8.run i))) => Alphabet.Fund (q2 (q8.run i))) (Alphabet.messageCode (q2 (q8.run i))) { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) } }) q35 q38 :);
                                   have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.job._proof_1 s (blank g) q12) _ q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.socket._proof_1 s (seed g)) _
                                   (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 q36) :); have q42 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s)
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (sample g) (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) (fun (i : ShelfModel.Sample) =>
                                   Alphabet.Owner.socket { time := OfNat.ofNat (nat_lit 0), level := Finset.sup { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) }.parents Alphabet.Owner.level + OfNat.ofNat
                                                             (nat_lit 1), nonce := OfNat.ofNat (nat_lit 0), handle := DFunLike.coe (F := Alphabet.Message (q2 (q8.run i)) ↪ Alphabet.Fund (q2 (q8.run i))) (β := fun (x : Alphabet.Message (q2
                                                             (q8.run i))) => Alphabet.Fund (q2 (q8.run i))) (Alphabet.messageCode (q2 (q8.run i))) { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) } }) q13 q41 :);
                                   have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q42 (@Transfer.tr_std q8.stage ℝ 0) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@post._proof_1 s
                                   (sample g) 0) _ q43 :); have q45 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                   (fixed Alphabet) Transfer.Prog.empty s) (plug (sample g)) (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) (fun (i : ShelfModel.Sample) => Alphabet.post
                                   (Alphabet.Owner.socket { time := OfNat.ofNat (nat_lit 0), level := Finset.sup { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) }.parents Alphabet.Owner.level + OfNat.ofNat
                                                              (nat_lit 1), nonce := OfNat.ofNat (nat_lit 0), handle := DFunLike.coe (F := Alphabet.Message (q2 (q8.run i)) ↪ Alphabet.Fund (q2 (q8.run i))) (β := fun (x : Alphabet.Message (q2
                                                              (q8.run i))) => Alphabet.Fund (q2 (q8.run i))) (Alphabet.messageCode (q2 (q8.run i))) { parents := ∅, guard := q9 i : Alphabet.Message (q2 (q8.run i)) } }) (OfNat.ofNat
                                   (nat_lit 0))) q13 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (HFinset (claims s)) _ g _ q9 q45 q10 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@Op.load._proof_1 s (plug (sample g)) g) _ q46 :); have q48 := (Transfer.tr_eq _ _ (Message.job (blank g) q12) (Op.load (plug (sample g)) g) _ _ q40 q47 :); have q50 := (fun (q49 : ShelfModel.Sample) =>
                                   @q0 (q2 (q8.run q49)) (q9 q49) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q48 q50) :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q7 q52 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q54 :)
                                 exact Transfer.doneClose _ _ q56); clear s seed_job g; intro s g); rfl

namespace Market
variable (M o)

theorem valid_seed (hg : B.Ok g) : M.Valid o {seed g} := by
  have c : (seed g).cluster = {seed g} := by simp [Owner.cluster,seed_parents]
  rw [← c]
  apply Valid.extend (by rw [seed_parents]; exact .bot)
  have place : (seed g).job.On (seed g).area := by
    rw [seed_job]; exact (g.onPlug _).mono (seed g).socket_in
  refine ⟨by rw [seed_parents]; exact Board.closed_bot,by simp [seed_parents],
    by rw [seed_job]; exact hg.inPlug _,by rw [c]; exact place,?_⟩
  rw [Owner.localJob,place.cut_eq,seed_parents,Board.jobs_bot]
  simp only [delta,bot_sup_eq,M.cost_empty,sub_zero,sub_self]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val o.unit
   let q6 := Tropic.Step.zero q4
   have q10 := fun (q8 : Tropic.Good q4 false false q5) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (Iff.mp (@RTrop.lt G 0 o.unit) (@Obs.pos G o))
     (Tropic.Step.of_zero q4 q5 true q8)
   have q12 := fun (q1 : ¬Obs.Vanish o 0) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v o.q) q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q10 rfl :)
   exact Classical.byContradiction q12)

theorem ready_sample (hg : B.Ok g) : M.Ready o (sample g) :=
  ⟨_,M.valid_seed o hg,(seed g).socket_in⟩

theorem exists_ready : ∃ f, M.Ready o f := ⟨_,M.ready_sample o B.ok_bot⟩

theorem silent_sample (hg : B.Ok g) : M.Silent o (plug (sample g) ▷ g) :=
  ⟨_,M.valid_seed o hg,.of_le (M.valid_seed o hg).ok (by rw [Board.jobs_only,seed_job])⟩

theorem sample_iff (hg : B.Ok g) (hh : B.Ok h) :
    M.Silent o (plug (sample g) ▷ h) ↔ M.Knows o g h := by
  refine ⟨fun p => ⟨hg,hh,?_⟩,fun p => (M.silent_sample o hg).trans (p.inPlug _)⟩
  have e := (p.knows (M.valid_seed o hg) ((h.onPlug _).mono (seed g).socket_in)).approx
  rw [Board.jobs_only,seed_job,← Op.load_sup,M.inPlug (hg.sup hh),M.inPlug hg] at e
  exact e
