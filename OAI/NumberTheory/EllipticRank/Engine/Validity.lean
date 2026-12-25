-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Board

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

namespace Market

/-- Local owner requirements. Last clause: parents pay enough
that one only needs to pay the local cut cost to run this job. -/
structure Certified (M : Market B) (o : Obs G) (j : Owner s) : Prop where
  closed : j.parents.Closed
  lower (i : Owner s) : i ∈ j.parents → i.level < j.level
  ok : B.Ok j.job
  place : j.job.On j.cluster.area
  fee : o.Vanish (M.delta j.parents.jobs j.job - M.cost j.localJob)

/-- A board we can use. Local requirements so that boards combine (`sup`,
`joinAll`) while extensions preserve price information (`Persist`). -/
structure Valid (M : Market B) (o : Obs G) (D : Board s) : Prop where
  light : o.q.Light D
  closed : D.Closed
  cert {j : Owner s} : j ∈ D → M.Certified o j

namespace Valid

theorem ok (p : M.Valid o D) : B.Ok D.jobs := by
  apply B.ok_splice _ _ (light_of_obs o p.light)
  intro j m
  rw [show opack Owner.job j = Owner.job j by (suffices q0 : ∀ {x10 : Alphabet}, ∀ (x11 : Alphabet.Owner x10), @Eq (Finset (Alphabet.Claim x10)) ((fun (x : Alphabet.Owner x10) => @Alphabet.Guard.shift x10 (@Alphabet.Owner.time x10 x)
                                                 (@Alphabet.Op.load x10 (@Alphabet.post x10 (@Alphabet.tick x10 (@Alphabet.Owner.time x10 x)) (@Alphabet.Owner.time x10 x)) (@Alphabet.Message.job x10 (@Function.invFun (Alphabet.Message x10)
                                                 (Alphabet.Fund x10) (Owner.readout._proof_1 (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Alphabet) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Alphabet) => Alphabet.Owner ρ.2)
                                                 (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) PUnit.unit x10) x)) (@DFunLike.coe (Function.Embedding (Alphabet.Message x10) (Alphabet.Fund x10)) (Alphabet.Message x10) (fun
                                                 (x : Alphabet.Message x10) => Alphabet.Fund x10) (@Function.instFunLikeEmbedding (Alphabet.Message x10) (Alphabet.Fund x10)) (Alphabet.messageCode x10)) (@Alphabet.Owner.handle x10 x))
                                                 (@Alphabet.Owner.socket x10 (@Alphabet.Owner.tick x10 x (@Neg.neg Real Real.instNeg (@Alphabet.Owner.time x10 x))))))) x11) (@Alphabet.Guard.shift x10 x11.time (@Alphabet.Op.load x10
                                                 (Alphabet.post (Alphabet.tick x11.time) x11.time) (@Alphabet.Message.job x10 (@Function.invFun (Alphabet.Message x10) (Alphabet.Fund x10) (Owner.readout._proof_1 ⟨⟨PUnit.unit, x10⟩, x11⟩)
                                                 (DFunLike.coe (Alphabet.messageCode x10)) x11.handle) (Alphabet.Owner.socket (Alphabet.Owner.tick x11 (-x11.time)))))) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q7 := owners s
                                                  let q8 := HFinset (claims s)
                                                  let q19 := fixed ℝ
                                                  have q47 := @Guard.shift._proof_1 s
                                                  let q53 := Owner.time j
                                                  let q54 : (Op s) := post (clk q53) q53
                                                  let q55 := Owner.tick j (-q53)
                                                  let q56 := Owner.socket q55
                                                  let q57 := Message.job (Owner.readout j) q56
                                                  let q58 := Op.load q54 q57
                                                  have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q86 := (fun (q4 : Reidx q1)
                                                    (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i))) (q6 : Rep q4.stage j q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _
                                                    (fun i => Alphabet.Owner (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                    (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ s q2 q3 q4))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _
                                                    (fun i => Alphabet.Claim (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                    (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ s q2 q3 q4))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :);
                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Finset (Alphabet.Claim (q2 (q4.run i)))) q9 q11 :);
                                                    have q48 : (∀ (q13 : Obj.El q7) (q14 : Reidx q4.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q14.run i)))), Rep q14.stage (α := fun (i : ShelfModel.Sample) =>
                                                      Alphabet.Owner (q2 (q4.run (q14.run i)))) q13 q15 → Rep q14.stage (α := fun (i : ShelfModel.Sample) => Alphabet.Guard (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) =>
                                                      Finset (Alphabet.Claim (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ).snd (β := fun (x : PUnit.{1}) => Alphabet)))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ)
                                                      (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q4.run (q14.run i)))) (q15 i).time) (Alphabet.Op.load (Alphabet.post (Alphabet.tick (q15 i).time) (q15 i).time)
                                                      (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q4.run (q14.run i))) ↪ Alphabet.Fund (q2 (q4.run (q14.run i)))) (β := fun (a : Alphabet.Message
                                                      (Sigma.snd (β := fun (x : PUnit.{1}) => Alphabet) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk
                                                      (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q4.run (q14.run i)))) (q15 i).time)))) => Alphabet.Fund (q2 (q4.run (q14.run i)))) (Alphabet.messageCode (q2 (q4.run
                                                      (q14.run i))))) (q15 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q15 i) (-(q15 i).time)))))).1.1.2) (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset
                                                      (Alphabet.Claim ρ.1.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Guard ρ.1.1.2) (fun
                                                      (ρ : (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun
                                                      (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim ρ.1.2)) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => ℝ) q19
                                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.time q13)) (Op.load (post (clk (Owner.time q13)) (Owner.time q13))
                                                      (Message.job (Owner.readout q13) (Owner.socket (Owner.tick q13 (-Owner.time q13)))))) q8 (q47 (Op.load (post (clk (Owner.time q13)) (Owner.time q13)) (Message.job (Owner.readout q13)
                                                      (Owner.socket (Owner.tick q13 (-Owner.time q13))))) (Owner.time q13))) fun (i : ShelfModel.Sample) => Alphabet.Guard.shift (Sigma.mk (β := fun
                                                      (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ).snd (β := fun (x : PUnit.{1}) => Alphabet)))) (Sigma.mk
                                                      (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q4.run (q14.run i)))) (q15 i).time) (Alphabet.Op.load (Alphabet.post
                                                      (Alphabet.tick (q15 i).time) (q15 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q4.run (q14.run i))) ↪ Alphabet.Fund (q2 (q4.run
                                                      (q14.run i)))) (β := fun (a : Alphabet.Message (Sigma.snd (β := fun (x : PUnit.{1}) => Alphabet) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun
                                                      (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q4.run (q14.run i)))) (q15 i).time)))) => Alphabet.Fund (q2 (q4.run (q14.run i))))
                                                      (Alphabet.messageCode (q2 (q4.run (q14.run i))))) (q15 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q15 i) (-(q15 i).time)))))).1.2 (Sigma.mk (β := fun
                                                      (ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) => Finset (Alphabet.Claim (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ).snd (β := fun (x : PUnit.{1}) => Alphabet)))) (Sigma.mk
                                                      (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q4.run (q14.run i)))) (q15 i).time) (Alphabet.Op.load (Alphabet.post
                                                      (Alphabet.tick (q15 i).time) (q15 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (F := Alphabet.Message (q2 (q4.run (q14.run i))) ↪ Alphabet.Fund (q2 (q4.run
                                                      (q14.run i)))) (β := fun (a : Alphabet.Message (Sigma.snd (β := fun (x : PUnit.{1}) => Alphabet) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun
                                                      (x : (_ : PUnit.{1}) × Alphabet) => ℝ) (Sigma.mk (β := fun (x : PUnit.{1}) => Alphabet) PUnit.unit (q2 (q4.run (q14.run i)))) (q15 i).time)))) => Alphabet.Fund (q2 (q4.run (q14.run i))))
                                                      (Alphabet.messageCode (q2 (q4.run (q14.run i))))) (q15 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q15 i) (-(q15 i).time)))))).2) := (fun (q13 : Obj.El q7)
                                                    (q14 : Reidx q4.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => let q17 := (Owner.time q13 :); let q18 : (Op s) := (post
                                                    (clk q17) q17 :); let q20 := (Owner.tick q13 (-q17) :); let q21 := (Owner.socket q20 :); let q22 := (Message.job (Owner.readout q13) q21 :); let q23 := (Op.load q18 q22 :);
                                                    have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
                                                    (Rep.reidx q3 q4) q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q7 _ q13 _ q15 q24 q16 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@Owner.time._proof_1 s q13) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q17 _ (fun i => (q15 i).time) q24 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@clk._proof_1 s q17) _ q27 :); have q29 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (clk q17) (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run i))⟩) (fun i => Alphabet.tick
                                                    (q15 i).time) q24 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q17 _ (fun i => (q15 i).time) q29 q26 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@post._proof_1 s (clk q17) q17) _ q30 :); have q32 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q18 (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run i))⟩) (fun i => Alphabet.post (Alphabet.tick
                                                    (q15 i).time) (q15 i).time) q24 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s q13) _ q25 :); have q34 := (@Transfer.Prog.models_push q14.stage
                                                    ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q13)
                                                    (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run i))⟩) (fun i => Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q14.run i))))) (q15 i).handle) q24 q33 :);
                                                    have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q17 _ (fun i => (q15 i).time) (@Transfer.Prog.models_empty q14.stage) q26 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@instNegHy._proof_1 ℝ Real.instNeg q17) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (-q17) _ (fun i => -(q15 i).time) q25 q36 :);
                                                    have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.tick._proof_1 s q13 (-q17)) _ q37 :); have q39 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                    Alphabet.Owner ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run i))⟩) (fun i =>
                                                    Alphabet.Owner.tick (q15 i) (-(q15 i).time)) q24 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.socket._proof_1 s q20) _ q39 :);
                                                    have q41 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) (Transfer.Prog.push
                                                    ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout q13)) q21
                                                    (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q14.run i))))) (q15 i).handle⟩) (fun i => Alphabet.Owner.socket
                                                    (Alphabet.Owner.tick (q15 i) (-(q15 i).time))) q34 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.job._proof_1 s (Owner.readout q13) q21) _ q41 :);
                                                    have q43 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q8 (Transfer.Prog.push
                                                    ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q18) q22 (fun i =>
                                                    ⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, Alphabet.post (Alphabet.tick (q15 i).time) (q15 i).time⟩) (fun i => Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2
                                                    (q4.run (q14.run i))))) (q15 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q15 i) (-(q15 i).time)))) q32 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@Op.load._proof_1 s q18 q22) _ q43 :); have q45 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q8
                                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q17) q23 (fun i =>
                                                    ⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, (q15 i).time⟩) (fun i => Alphabet.Op.load (Alphabet.post (Alphabet.tick (q15 i).time) (q15 i).time) (Alphabet.Message.job (Function.invFun
                                                    (DFunLike.coe (Alphabet.messageCode (q2 (q4.run (q14.run i))))) (q15 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q15 i) (-(q15 i).time))))) q27 q44 :);
                                                    (Transfer.Prog.rep_read _ _ _ _ _ (@Guard.shift._proof_1 s q23 q17) _ q45 :) :); have q49 := (opack_rep q7 q8 Owner.job _ _ (fun i x => Alphabet.Guard.shift x.time (Alphabet.Op.load
                                                    (Alphabet.post (Alphabet.tick x.time) x.time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) x.handle) (Alphabet.Owner.socket
                                                    (Alphabet.Owner.tick x (-x.time)))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q4.stage)
                                                    (@Rep.reidx q1 _ _ s q2 q3 q4))) q11 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 q8) _ (opack Owner.job) _ (fun i x => Alphabet.Guard.shift x.time
                                                    (Alphabet.Op.load (Alphabet.post (Alphabet.tick x.time) x.time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) x.handle)
                                                    (Alphabet.Owner.socket (Alphabet.Owner.tick x (-x.time)))))) q12 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ j _ q5 q50 q6 :);
                                                    have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q8 (opack Owner.job) j) _ q51 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                    (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q7 _ j _ q5 q59 q6 :);
                                                    have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.time._proof_1 s j) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q53 _ (fun i => (q5 i).time) q59 q61 :);
                                                    have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@clk._proof_1 s q53) _ q62 :); have q64 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2)
                                                    (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (clk q53) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Alphabet.tick
                                                    (q5 i).time) q59 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q53 _ (fun i => (q5 i).time) q64 q61 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@post._proof_1 s (clk q53) q53) _ q65 :); have q67 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q54 (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Alphabet.post (Alphabet.tick (q5 i).time)
                                                    (q5 i).time) q59 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.readout._proof_2 s j) _ q60 :); have q69 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet)
                                                    (fun ρ => Alphabet.Message ρ.2) (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout j) (fun i => ⟨PUnit.unit, q2
                                                    (q4.run i)⟩) (fun i => Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) (q5 i).handle) q59 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q53 _
                                                    (fun i => (q5 i).time) (@Transfer.Prog.models_empty q4.stage) q61 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q53) _ q70 :);
                                                    have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (-q53) _ (fun i => -(q5 i).time) q60 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.tick._proof_1 s j
                                                    (-q53)) _ q72 :); have q74 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                    (fixed Alphabet) Transfer.Prog.empty s) q55 (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Alphabet.Owner.tick (q5 i) (-(q5 i).time)) q59 q73 :);
                                                    have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@Owner.socket._proof_1 s q55) _ q74 :); have q76 := (@Transfer.Prog.models_push q4.stage
                                                    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Message ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Message ρ.2)
                                                    (messages s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (Owner.readout j)) q56 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Function.invFun
                                                    (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) (q5 i).handle⟩) (fun i => Alphabet.Owner.socket (Alphabet.Owner.tick (q5 i) (-(q5 i).time))) q69 q75 :);
                                                    have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@Message.job._proof_1 s (Owner.readout j) q56) _ q76 :); have q78 := (@Transfer.Prog.models_push q4.stage
                                                    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q54) q57 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Alphabet.post (Alphabet.tick (q5 i).time)
                                                    (q5 i).time⟩) (fun i => Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) (q5 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q5 i)
                                                    (-(q5 i).time)))) q67 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.load._proof_1 s q54 q57) _ q78 :); have q80 := (@Transfer.Prog.models_push q4.stage
                                                    ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q19 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                    Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q53) q58 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, (q5 i).time⟩) (fun i => Alphabet.Op.load (Alphabet.post (Alphabet.tick (q5 i).time)
                                                    (q5 i).time) (Alphabet.Message.job (Function.invFun (DFunLike.coe (Alphabet.messageCode (q2 (q4.run i)))) (q5 i).handle) (Alphabet.Owner.socket (Alphabet.Owner.tick (q5 i)
                                                    (-(q5 i).time))))) q62 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@Guard.shift._proof_1 s q58 q53) _ q80 :); have q82 := (Transfer.tr_eq _ _ (ieval (opack Owner.job) j)
                                                    (Owner.job j) _ _ q52 q81 :); have q84 := (fun (q83 : ShelfModel.Sample) => @q0 (q2 (q4.run q83)) (q5 q83) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q82 q84) :) :);
                                                    (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q86 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q88 :)
                                                  exact Transfer.doneClose _ _ q90); clear s B M D ok p j m; intro s j); rfl]
  exact (p.cert m).ok

theorem place (p : M.Valid o D) : D.jobs.On D.area := by
  intro c m
  obtain ⟨j,v,w⟩ := Board.mem_jobs.mp m
  exact ((p.cert v).place.mono (Board.area_mono (p.closed.sub v))) c w

theorem bot : M.Valid o ⊥ := ⟨light_bot,Board.closed_bot,by simp⟩

theorem sup (p : M.Valid o D) (q : M.Valid o E) : M.Valid o (D ⊔ E) :=
  ⟨light_sup p.light q.light,p.closed.sup q.closed,
    fun {_} m => (mem_sup.mp m).elim (fun v => p.cert v) (fun v => q.cert v)⟩

theorem down (p : M.Valid o D) (closed : E.Closed) (l : E ≤ D) : M.Valid o E :=
  ⟨light_mono p.light l,closed,fun {_} m => p.cert (l m)⟩

theorem extend (p : M.Valid o j.parents) (cj : M.Certified o j) :
    M.Valid o j.cluster := by
  refine ⟨light_sup p.light inferInstance,Owner.closed p.closed, ?_⟩
  intro i m
  rcases mem_sup.mp m with v|v
  · exact p.cert v
  · obtain rfl : i = j := by simpa using v
    exact cj

variable {I : NSA.Obj} (F : I ⟶ᵢ HFinset (owners s))

theorem batch {t : HFinset I} (ht : o.q.Light t) (p : ∀ i ∈ t, M.Valid o (F i)) :
    M.Valid o (splice t F) := by
  refine ⟨light_splice ht (fun i m => (p i m).light),
    Board.closed_splice t F (fun i m => (p i m).closed), ?_⟩
  intro j m
  obtain ⟨k,v,w⟩ := mem_splice.mp m
  exact (p k v).cert w

theorem joinAll [o.q.Small I] (p : ∀ i, M.Valid o (F i)) : M.Valid o (gather F) := by
  have := o.q.small_hFinite I
  rw [gather_splice]; exact batch F inferInstance (fun i _ => p i)
