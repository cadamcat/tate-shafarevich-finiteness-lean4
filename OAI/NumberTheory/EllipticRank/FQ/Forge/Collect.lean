-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Plan

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

def Plan.lockup (E : Plan a) := E.full (seeAll a)

theorem Plan.ok_lockup (E : Plan a) : (stock z).Ok E.lockup :=
  E.ok_full ((layout z).sense_eye a)

/-- Length reader working across Eyes. -/
def Method.lengthRead (τ : Method z) (E : Plan a) : Oracle.Read :=
  τ.bill E.lockup - τ.bill E.g

theorem Method.legal_lengthRead (τ : Method z) :
    Legal (fun a => @lengthRead z a τ) := by unfold lengthRead Plan.lockup; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q5 := (Input.sig z).toKnobs
                                                                             have q14 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                             let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds
                                                                             let q16 := modes z
                                                                             let q24 := internalSpace Dyn
                                                                             let q28 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ
                                                                             let q33 := fun (ρ : PUnit.{1}) => Frame
                                                                             let q34 := fun (ρ : Sigma q33) => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))
                                                                             let q35 := fun (ρ : Sigma q34) => Option ρ.1.2.K.V
                                                                             let q36 := fun (ρ : Sigma q35) => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)
                                                                             let q37 := Transfer.Prog.push PUnit.{1} q33 (fixed Frame) Transfer.Prog.empty z.f
                                                                             let q46 := fun (ρ : { ρ : (_ : Sigma q33) × Type // Finite ρ.2 }) => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))
                                                                             have q47 := @room._proof_1 z
                                                                             have q52 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type 1)))
                                                                             let q53 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))
                                                                             let q79 := fun (ρ : Sigma q33) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
                                                                             let q85 := fun (ρ : (ρ : (ρ : Sigma q33) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
                                                                             let q90 := fun (ρ : (ρ : Sigma q79) × Assign ρ.2) => Option ρ.1.1.2.K.V
                                                                             exact fun (q1 : Probe) => have q195 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → q5.Wire) (q6 : Plot q4) => have q193 := (fun
                                                                               (q7 : Probe) (q8 : Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : (j : Obj.El q7.obj) → Plan (q4 (ieval q8 j))) (q10 : Plot q9) => have q13 := (fun
                                                                               (q11 : Obj.El q7.obj) => @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (bill τ (Card.full (q9 q11) (seeAll (q4 (ieval q8 q11))))) (bill τ
                                                                               (q9 q11).g) :); have q17 := (@legal_ieval_const (NSA.Arr q16 Oracle.Read) Oracle.Read (source τ) q7 :); have q19 := (fun (q18 : Obj.El q7.obj) =>
                                                                               @instTestableModes z :); have q115 := (fun (q20 : Probe) (q21 : Obj.El (NSA.Arr q20.obj q7.obj)) (q22 : Obj.El q20.obj → Obj.El q16) (q23 : Plot q22) =>
                                                                               have q29 : (∀ (q25 : Obj.El q20.obj), @Transfer.Prog.Fits ((ρ : Sigma q28) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ => ρ.1.2 - ρ.2) (@Transfer.Prog.push
                                                                                 (Sigma q28) (fun ρ => ρ.1.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q28 (NSA.Arr Oracle.Worlds (fixed ℝ)) q15
                                                                                 (Reel.reader (Song.play (Firing.panel (Firing.back (q22 q25) (Card.full (q9 (ieval q21 q25)) (seeAll (q4 (ieval q8 (ieval q21 q25)))))) (q22 q25) (Card.full
                                                                                 (q9 (ieval q21 q25)) (seeAll (q4 (ieval q8 (ieval q21 q25))))))))) (@Reel.reader z (Bed.stage (room (q22 q25) (root (Card.full (q9 (ieval q21 q25)) (seeAll (q4
                                                                                 (ieval q8 (ieval q21 q25)))))))) (q22 q25) (Song.play 0))) (NSA.Arr Oracle.Worlds (fixed ℝ))) := (fun (q25 : Obj.El q20.obj) => let q26 := (Card.full (q9
                                                                               (ieval q21 q25)) (seeAll (q4 (ieval q8 (ieval q21 q25)))) :); (@instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader (Song.play (Firing.panel
                                                                               (Firing.back (q22 q25) q26) (q22 q25) q26))) (@Reel.reader z (Bed.stage (room (q22 q25) (root q26))) (q22 q25) (Song.play 0)) :) :);
                                                                               have q38 : (∀ (q30 : Obj.El q20.obj), Transfer.Prog.Fits (Sigma q36) (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2)
                                                                                 (Transfer.Prog.push (Sigma q35) q36 (tapes (Bed.stage (room (q22 q30) (root (Card.full (q9 (ieval q21 q30)) (seeAll (q4 (ieval q8 (ieval q21 q30))))))))
                                                                                 (q22 q30)) (Transfer.Prog.push (Sigma q34) q35 q16 (Transfer.Prog.push (Sigma q33) q34 (contexts z) q37 (Bed.stage (room (q22 q30) (root (Card.full (q9
                                                                                 (ieval q21 q30)) (seeAll (q4 (ieval q8 (ieval q21 q30))))))))) (q22 q30)) (Song.play (Firing.panel (Firing.back (q22 q30) (Card.full (q9 (ieval q21 q30))
                                                                                 (seeAll (q4 (ieval q8 (ieval q21 q30)))))) (q22 q30) (Card.full (q9 (ieval q21 q30)) (seeAll (q4 (ieval q8 (ieval q21 q30)))))))) Oracle.Read) := (fun
                                                                               (q30 : Obj.El q20.obj) => let q31 := (Card.full (q9 (ieval q21 q30)) (seeAll (q4 (ieval q8 (ieval q21 q30)))) :); (@Reel.reader._proof_1 z (Bed.stage (room
                                                                               (q22 q30) (root q31))) (q22 q30) (Song.play (Firing.panel (Firing.back (q22 q30) q31) (q22 q30) q31)) :) :); have q39 := (@legal_auto _ _ _ (instAllLegalEl
                                                                               (fixed (Option (Sigma q33)))) q37 q20 :); have q42 := (fun (q40 : Obj.El q20.obj) => @Bed.stage._proof_1 z (room (q22 q40) (root (Card.full (q9 (ieval q21 q40))
                                                                               (seeAll (q4 (ieval q8 (ieval q21 q40))))))) :); have q48 : (∀ (q43 : Obj.El q20.obj), @Transfer.Prog.Fits (Sigma q46) (fun ρ => Slab (Catalog.Sym
                                                                                                                                 (Catalog.tokens ρ.1.1.1.2.C))) (fun (ρ : Sigma q46) => @Slab.pi (Catalog.Slot (Catalog.tokens ρ.1.1.1.2.C))
                                                                                                                                 (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (Bed.pi._proof_1 ρ)) ρ.2)
                                                                                                                                 (Transfer.Prog.push { ρ : (_ : Sigma q33) × Type // Finite ρ.2 } q46 (NSA.Arr (FiniteEnum.idx (root (Card.full
                                                                                                                                 (q9 (ieval q21 q43)) (seeAll (q4 (ieval q8 (ieval q21 q43))))))) (beds z)) (Transfer.Prog.assumeProof
                                                                                                                                 ((_ : Sigma q33) × Type) (fun (ρ : (_ : Sigma q33) × Type) => Finite ρ.2) (HFinite (FiniteEnum.idx (root
                                                                                                                                 (Card.full (q9 (ieval q21 q43)) (seeAll (q4 (ieval q8 (ieval q21 q43)))))))) (Transfer.Prog.push (Sigma q33)
                                                                                                                                 (fun (ρ : Sigma q33) => Type) (GermKit.U.standard Type) q37 (FiniteEnum.idx (root (Card.full (q9
                                                                                                                                 (ieval q21 q43)) (seeAll (q4 (ieval q8 (ieval q21 q43)))))))) (q47 (root (Card.full (q9 (ieval q21 q43))
                                                                                                                                 (seeAll (q4 (ieval q8 (ieval q21 q43)))))))) (shelf (q22 q43) (root (Card.full (q9 (ieval q21 q43)) (seeAll (q4
                                                                                                                                 (ieval q8 (ieval q21 q43)))))))) (beds z)) := (fun (q43 : Obj.El q20.obj) => let q44 := (root (Card.full (q9
                                                                               (ieval q21 q43)) (seeAll (q4 (ieval q8 (ieval q21 q43))))) :); (@Bed.pi._proof_2 z _ (@room._proof_1 z q44) (shelf (q22 q43) q44) :) :); have q51 := (fun
                                                                               (q49 : Obj.El q20.obj) => @room._proof_1 z (root (Card.full (q9 (ieval q21 q49)) (seeAll (q4 (ieval q8 (ieval q21 q49)))))) :); have q56 := (fun
                                                                               (q54 : Obj.El q20.obj) => @root._proof_1 z (Card.full (q9 (ieval q21 q54)) (seeAll (q4 (ieval q8 (ieval q21 q54))))) :); have q59 := (fun
                                                                               (q57 : Obj.El q20.obj) => @socket._proof_1 z (q4 (ieval q8 (ieval q21 q57))) :); have q60 := (Plot.app (@legal_ieval_const q20.obj q7.obj q21 q20)
                                                                               (plot_id q20) :); have q61 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q20) q60 :); have q62 := (Transfer.Prog.plot_push _ (fun ρ => Shape ρ.2.g) q39
                                                                               (plot_val (Plot.app (Plot.asLegal q6 q20) q61)) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ (@Card.legal_full (abc z) z.G (stock z) q20) (fun i => socket (q4
                                                                               (ieval q8 (ieval q21 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q62) :); have q64 := (Plot.app q63 (Plot.app (Plot.asLegal q10 q20) q60) :);
                                                                               have q67 := (fun (q65 : Obj.El q20.obj) => @seeAll._proof_1 z (q4 (ieval q8 (ieval q21 q65))) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun i => seeAll (q4
                                                                               (ieval q8 (ieval q21 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q62) :); have q69 := (Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim
                                                                               (letters ρ.2))) q39 q68 :); have q70 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => root (Card.full (q9 (ieval q21 i)) (seeAll (q4
                                                                               (ieval q8 (ieval q21 i)))))) (@legal_auto _ _ _ q52 q53 q20) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q69) :); have q71 := (Transfer.Prog.plot_readType _
                                                                               (fun ρ => FiniteEnum.Seq ρ.2) q70 :); have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => FiniteEnum.idx (root (Card.full (q9 (ieval q21 i))
                                                                               (seeAll (q4 (ieval q8 (ieval q21 i))))))) q39 q71 :); have q73 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q51 q72 :); have q76 := (fun
                                                                               (q74 : Obj.El q20.obj) => @shelf._proof_1 z (q22 q74) (root (Card.full (q9 (ieval q21 q74)) (seeAll (q4 (ieval q8 (ieval q21 q74)))))) :);
                                                                               have q77 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 (@Transfer.Prog.plot_push q20 _ _ _ _ _ (@Transfer.Prog.plot_push q20 _ _ _ _ q22 q39 q23)
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q69)) :); have q78 := (@Transfer.Prog.plot_push _ _ q46 _ _ (fun i => shelf (q22 i) (root (Card.full (q9 (ieval q21 i))
                                                                               (seeAll (q4 (ieval q8 (ieval q21 i))))))) q73 q77 :); have q80 := (@Transfer.Prog.plot_push _ _ q79 _ _ (fun i => room (q22 i) (root (Card.full (q9
                                                                               (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i))))))) q39 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q78) :); have q81 := (@Transfer.Prog.plot_push _ _ q34 _ _
                                                                               (fun i => Bed.stage (room (q22 i) (root (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))))) q39
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q80) :); have q86 : (∀ (q82 : Obj.El q20.obj), Transfer.Prog.Fits (Sigma q85) (fun ρ => Tape ρ.1.2.c
                                                                                                                                    (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                                                    ((ρ : (ρ : Sigma q33) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q85 (songs (room
                                                                                                                                    (q22 q82) (root (Card.full (q9 (ieval q21 q82)) (seeAll (q4 (ieval q8 (ieval q21 q82))))))) (q22 q82))
                                                                                                                                    (Transfer.Prog.push ((ρ : Sigma q33) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym
                                                                                                                                    (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push (Sigma q33) (fun ρ => Option ρ.2.K.V) q16 q37
                                                                                                                                    (q22 q82)) (room (q22 q82) (root (Card.full (q9 (ieval q21 q82)) (seeAll (q4 (ieval q8
                                                                                                                                    (ieval q21 q82)))))))) (Firing.panel (Firing.back (q22 q82) (Card.full (q9 (ieval q21 q82)) (seeAll (q4
                                                                                                                                    (ieval q8 (ieval q21 q82)))))) (q22 q82) (Card.full (q9 (ieval q21 q82)) (seeAll (q4 (ieval q8
                                                                                                                                    (ieval q21 q82))))))) (tapes (Bed.stage (room (q22 q82) (root (Card.full (q9 (ieval q21 q82)) (seeAll (q4
                                                                                                                                    (ieval q8 (ieval q21 q82)))))))) (q22 q82))) := (fun (q82 : Obj.El q20.obj) => let q83 := (Card.full (q9
                                                                               (ieval q21 q82)) (seeAll (q4 (ieval q8 (ieval q21 q82)))) :); (@Song.play._proof_1 z (room (q22 q82) (root q83)) (q22 q82) (Firing.panel (Firing.back
                                                                               (q22 q82) q83) (q22 q82) q83) :) :); have q91 : (∀ (q87 : Obj.El q20.obj), Transfer.Prog.Fits ((ρ : Sigma q90) × Finset (Alphabet.Claim (letters ρ.1.1.1.2)))
                                                                                                                      (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ => Assign.panel ρ.1.1.2 ρ.1.2 ρ.2)
                                                                                                                      (Transfer.Prog.push (Sigma q90) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (HFinset (claims (abc z)))
                                                                                                                      (Transfer.Prog.push ((ρ : Sigma q79) × Assign ρ.2) q90 q16 (Transfer.Prog.push (Sigma q79) (fun ρ => Assign ρ.2) (firings
                                                                                                                      (room (q22 q87) (root (Card.full (q9 (ieval q21 q87)) (seeAll (q4 (ieval q8 (ieval q21 q87)))))))) (Transfer.Prog.push
                                                                                                                      (Sigma q33) q79 (beds z) q37 (room (q22 q87) (root (Card.full (q9 (ieval q21 q87)) (seeAll (q4 (ieval q8
                                                                                                                      (ieval q21 q87)))))))) (Firing.back (q22 q87) (Card.full (q9 (ieval q21 q87)) (seeAll (q4 (ieval q8 (ieval q21 q87)))))))
                                                                                                                      (q22 q87)) (Card.full (q9 (ieval q21 q87)) (seeAll (q4 (ieval q8 (ieval q21 q87)))))) (songs (room (q22 q87) (root
                                                                                                                      (Card.full (q9 (ieval q21 q87)) (seeAll (q4 (ieval q8 (ieval q21 q87))))))) (q22 q87))) := (fun (q87 : Obj.El q20.obj) =>
                                                                               let q88 := (Card.full (q9 (ieval q21 q87)) (seeAll (q4 (ieval q8 (ieval q21 q87)))) :); (@Firing.panel._proof_1 z (room (q22 q87) (root q88)) (Firing.back
                                                                               (q22 q87) q88) (q22 q87) q88 :) :); have q94 := (fun (q92 : Obj.El q20.obj) => @rack._proof_1 z (q22 q92) (root (Card.full (q9 (ieval q21 q92)) (seeAll (q4
                                                                               (ieval q8 (ieval q21 q92)))))) :); have q95 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q94 (@Transfer.Prog.plot_push q20 _ _ _ _ _
                                                                               (@Transfer.Prog.plot_push q20 _ _ _ _ q22 q39 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q69)) :); have q96 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                               Assign ρ.2) _ _ (fun i => Firing.back (q22 i) (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))) q80 q95 :);
                                                                               have q97 := (Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (Transfer.Prog.plot_push _ q90 q96 q23) q68 :);
                                                                               have q98 := (Transfer.Prog.plot_push _ (fun ρ => Option ρ.2.K.V) q39 q23 :); have q99 := (@Transfer.Prog.plot_push _ _ (fun ρ => Slab (Catalog.Sym
                                                                               (Catalog.tokens ρ.1.2.C))) _ _ (fun i => room (q22 i) (root (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i))))))) q98
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q78) :); have q100 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => Firing.panel (Firing.back (q22 i) (Card.full (q9
                                                                               (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))) (q22 i) (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))) q99
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q97) :); have q101 := (@Transfer.Prog.plot_push _ _ q36 _ _ (fun i => Song.play (Firing.panel (Firing.back (q22 i)
                                                                               (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))) (q22 i) (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))))
                                                                               (Transfer.Prog.plot_push _ q35 q81 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q100) :); have q102 := (@Transfer.Prog.plot_push _ _ q28 _ _ (fun i =>
                                                                               Reel.reader (Song.play (Firing.panel (Firing.back (q22 i) (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))) (q22 i) (Card.full (q9
                                                                               (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))))) (@legal_auto _ _ _ q14 q15 q20) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q101) :); have q105 := (fun
                                                                               (q103 : Obj.El q20.obj) => @Reel.reader._proof_1 z (Bed.stage (room (q22 q103) (root (Card.full (q9 (ieval q21 q103)) (seeAll (q4 (ieval q8
                                                                               (ieval q21 q103)))))))) (q22 q103) (Song.play 0) :); have q108 := (fun (q106 : Obj.El q20.obj) => @Song.play._proof_1 z (room (q22 q106) (root (Card.full (q9
                                                                               (ieval q21 q106)) (seeAll (q4 (ieval q8 (ieval q21 q106))))))) (q22 q106) 0 :); have q111 := (fun (q109 : Obj.El q20.obj) => @Song.instZero._proof_1 z (room
                                                                               (q22 q109) (root (Card.full (q9 (ieval q21 q109)) (seeAll (q4 (ieval q8 (ieval q21 q109))))))) (q22 q109) :); have q112 := (Transfer.Prog.plot_push _ q85 q99
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q99) :); have q113 := (@Transfer.Prog.plot_push _ _ q36 _ _ (fun i => Song.play 0)
                                                                               (Transfer.Prog.plot_push _ q35 q81 q23) (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q112) :); have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _
                                                                               (fun (i : Obj.El q20.obj) => @Reel.reader z (Bed.stage (room (q22 i) (root (Card.full (q9 (ieval q21 i)) (seeAll (q4 (ieval q8 (ieval q21 i)))))))) (q22 i)
                                                                               (Song.play 0)) q102 (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q113) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q114 :) :); have q116 := (@plot_fun q7
                                                                               (fun i => Obj.El q16) (fun i x => Obj.El Oracle.Read) q24 q24 (fun i => instLawElInternalSpaceDyn q16) (fun i x => instLawElInternalSpaceDyn Oracle.Read)
                                                                               (fun i v => Firing.invoice v (Card.full (q9 i) (seeAll (q4 (ieval q8 i))))) q115 :); have q117 := (@plot_opack _ _ _ q19 _
                                                                               (@legal_auto _ _ _ indexAllLegal q16 q7) (@legal_auto _ _ _ indexAllLegal Oracle.Read q7) q116 :); have q118 := (@Transfer.Prog.plot_push _ _ q28 _ _ (fun i =>
                                                                               bill τ (Card.full (q9 i) (seeAll (q4 (ieval q8 i))))) (@legal_auto _ _ _ q14 q15 q7) (Plot.app q17 q117) :); have q189 := (fun (q119 : Probe) (q120 : Obj.El
                                                                               (NSA.Arr q119.obj q7.obj)) (q121 : Obj.El q119.obj → Obj.El q16) (q122 : Plot q121) => have q125 := (fun (q123 : Obj.El q119.obj) =>
                                                                               @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader (Song.play (Firing.panel (Firing.back (q121 q123) (q9 (ieval q120 q123)).g) (q121 q123) (q9
                                                                               (ieval q120 q123)).g))) (@Reel.reader z (Bed.stage (room (q121 q123) (root (q9 (ieval q120 q123)).g))) (q121 q123) (Song.play 0)) :); have q128 := (fun
                                                                               (q126 : Obj.El q119.obj) => @Reel.reader._proof_1 z (Bed.stage (room (q121 q126) (root (q9 (ieval q120 q126)).g))) (q121 q126) (Song.play (Firing.panel
                                                                               (Firing.back (q121 q126) (q9 (ieval q120 q126)).g) (q121 q126) (q9 (ieval q120 q126)).g)) :); have q129 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option
                                                                               (Sigma q33)))) q37 q119 :); have q132 := (fun (q130 : Obj.El q119.obj) => @Bed.stage._proof_1 z (room (q121 q130) (root (q9 (ieval q120 q130)).g)) :);
                                                                               have q135 := (fun (q133 : Obj.El q119.obj) => @Bed.pi._proof_2 z _ (@room._proof_1 z (root (q9 (ieval q120 q133)).g)) (shelf (q121 q133) (root (q9
                                                                               (ieval q120 q133)).g)) :); have q137 := (fun (q136 : Obj.El q119.obj) => @room._proof_1 z (root (q9 (ieval q120 q136)).g) :); have q139 := (fun
                                                                               (q138 : Obj.El q119.obj) => @root._proof_1 z ((q9 (ieval q120 q138)).g) :); have q142 := (fun (q140 : Obj.El q119.obj) => @socket._proof_1 z (q4 (ieval q8
                                                                               (ieval q120 q140))) :); have q143 := (Plot.app (@legal_ieval_const q119.obj q7.obj q120 q119) (plot_id q119) :); have q144 := (Plot.app
                                                                               (@legal_ieval_const q7.obj q2.obj q8 q119) q143 :); have q145 := (Transfer.Prog.plot_push _ (fun ρ => Shape ρ.2.g) q129 (plot_val (Plot.app
                                                                               (Plot.asLegal q6 q119) q144)) :); have q146 := (@Plot.app _ _ _ _ _ _ _ _ (@Card.legal_g (abc z) z.G (stock z) q119) (fun i => socket (q4 (ieval q8
                                                                               (ieval q120 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q142 q145) :); have q147 := (Plot.app q146 (Plot.app (Plot.asLegal q10 q119) q143) :);
                                                                               have q148 := (Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q129 q147 :); have q149 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                               Finset ρ.2) _ _ (fun i => root (q9 (ieval q120 i)).g) (@legal_auto _ _ _ q52 q53 q119) (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q148) :);
                                                                               have q150 := (Transfer.Prog.plot_readType _ (fun ρ => FiniteEnum.Seq ρ.2) q149 :); have q151 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i =>
                                                                               FiniteEnum.idx (root (q9 (ieval q120 i)).g)) q129 q150 :); have q152 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q137 q151 :);
                                                                               have q155 := (fun (q153 : Obj.El q119.obj) => @shelf._proof_1 z (q121 q153) (root (q9 (ieval q120 q153)).g) :);
                                                                               have q156 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q155 (@Transfer.Prog.plot_push q119 _ _ _ _ _ (@Transfer.Prog.plot_push q119 _ _ _ _ q121 q129 q122)
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q148)) :); have q157 := (@Transfer.Prog.plot_push _ _ q46 _ _ (fun i => shelf (q121 i) (root (q9
                                                                               (ieval q120 i)).g)) q152 q156 :); have q158 := (@Transfer.Prog.plot_push _ _ q79 _ _ (fun i => room (q121 i) (root (q9 (ieval q120 i)).g)) q129
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q135 q157) :); have q159 := (@Transfer.Prog.plot_push _ _ q34 _ _ (fun i => Bed.stage (room (q121 i) (root (q9
                                                                               (ieval q120 i)).g))) q129 (@Transfer.Prog.plot_read _ _ _ _ _ _ q132 q158) :); have q162 := (fun (q160 : Obj.El q119.obj) => @Song.play._proof_1 z (room
                                                                               (q121 q160) (root (q9 (ieval q120 q160)).g)) (q121 q160) (Firing.panel (Firing.back (q121 q160) (q9 (ieval q120 q160)).g) (q121 q160) (q9
                                                                               (ieval q120 q160)).g) :); have q165 := (fun (q163 : Obj.El q119.obj) => @Firing.panel._proof_1 z (room (q121 q163) (root (q9 (ieval q120 q163)).g)) (Firing.back
                                                                               (q121 q163) (q9 (ieval q120 q163)).g) (q121 q163) ((q9 (ieval q120 q163)).g) :); have q168 := (fun (q166 : Obj.El q119.obj) => @rack._proof_1 z (q121 q166) (root
                                                                               (q9 (ieval q120 q166)).g) :); have q169 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q168 (@Transfer.Prog.plot_push q119 _ _ _ _ _
                                                                               (@Transfer.Prog.plot_push q119 _ _ _ _ q121 q129 q122) (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q148)) :); have q170 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                               Assign ρ.2) _ _ (fun i => Firing.back (q121 i) (q9 (ieval q120 i)).g) q158 q169 :); have q171 := (Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim
                                                                               (letters ρ.1.1.1.2))) (Transfer.Prog.plot_push _ q90 q170 q122) q147 :); have q172 := (Transfer.Prog.plot_push _ (fun ρ => Option ρ.2.K.V) q129 q122 :);
                                                                               have q173 := (@Transfer.Prog.plot_push _ _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) _ _ (fun i => room (q121 i) (root (q9 (ieval q120 i)).g)) q172
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q135 q157) :); have q174 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => Firing.panel (Firing.back (q121 i) (q9
                                                                               (ieval q120 i)).g) (q121 i) (q9 (ieval q120 i)).g) q173 (@Transfer.Prog.plot_read _ _ _ _ _ _ q165 q171) :); have q175 := (@Transfer.Prog.plot_push _ _ q36 _ _
                                                                               (fun i => Song.play (Firing.panel (Firing.back (q121 i) (q9 (ieval q120 i)).g) (q121 i) (q9 (ieval q120 i)).g)) (Transfer.Prog.plot_push _ q35 q159 q122)
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q162 q174) :); have q176 := (@Transfer.Prog.plot_push _ _ q28 _ _ (fun i => Reel.reader (Song.play (Firing.panel
                                                                               (Firing.back (q121 i) (q9 (ieval q120 i)).g) (q121 i) (q9 (ieval q120 i)).g))) (@legal_auto _ _ _ q14 q15 q119)
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q175) :); have q179 := (fun (q177 : Obj.El q119.obj) => @Reel.reader._proof_1 z (Bed.stage (room (q121 q177) (root (q9
                                                                               (ieval q120 q177)).g))) (q121 q177) (Song.play 0) :); have q182 := (fun (q180 : Obj.El q119.obj) => @Song.play._proof_1 z (room (q121 q180) (root (q9
                                                                               (ieval q120 q180)).g)) (q121 q180) 0 :); have q185 := (fun (q183 : Obj.El q119.obj) => @Song.instZero._proof_1 z (room (q121 q183) (root (q9
                                                                               (ieval q120 q183)).g)) (q121 q183) :); have q186 := (Transfer.Prog.plot_push _ q85 q173 (@Transfer.Prog.plot_read _ _ _ _ _ _ q185 q173) :);
                                                                               have q187 := (@Transfer.Prog.plot_push _ _ q36 _ _ (fun i => Song.play 0) (Transfer.Prog.plot_push _ q35 q159 q122)
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q182 q186) :); have q188 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun (i : Obj.El q119.obj) =>
                                                                               @Reel.reader z (Bed.stage (room (q121 i) (root (q9 (ieval q120 i)).g))) (q121 i) (Song.play 0)) q176 (@Transfer.Prog.plot_read _ _ _ _ _ _ q179 q187) :);
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q125 q188 :) :); have q190 := (@plot_fun q7 (fun i => Obj.El q16) (fun i x => Obj.El Oracle.Read) q24 q24 (fun i =>
                                                                               instLawElInternalSpaceDyn q16) (fun i x => instLawElInternalSpaceDyn Oracle.Read) (fun i v => Firing.invoice v (q9 i).g) q189 :);
                                                                               have q191 := (@plot_opack _ _ _ q19 _ (@legal_auto _ _ _ indexAllLegal q16 q7) (@legal_auto _ _ _ indexAllLegal Oracle.Read q7) q190 :);
                                                                               have q192 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun i => bill τ (q9 i).g) q118 (Plot.app q17 q191) :);
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q192 :) :); (@plot_fun q2 (fun i => Plan (q4 i)) (fun i x => Obj.El Oracle.Read) Card.space q24 (fun i =>
                                                                               Card.instLawSpace) (fun i x => instLawElInternalSpaceDyn Oracle.Read) (fun i E => bill τ (Card.full E (seeAll (q4 i))) - bill τ E.g) q193 :) :);
                                                                               (@plot_fun q1 (fun i => q5.Wire) (fun i x => Plan x → Obj.El Oracle.Read) (internalSpace Dyn) (Space.hom Card.space q24) (fun i => instLawSubtype fun a =>
                                                                                  Input.Active z a) (fun i x => instLawForallHom) (fun i a E => bill τ (Card.full E (seeAll a)) - bill τ E.g) q195 :))

namespace Lab

theorem length_reads (L : Lab z) (E : Plan a) :
    Reads z L.ω (L.τ.lengthRead E) (L.zone E).dim :=
  (L.reads E.ok_lockup).sub (L.reads E.ok)

def length (ω : Oracle.Eye) (v : Mode z) {a : z.sig.Wire} (E : Plan a) :=
  ((single ω v).zone E).dim

theorem length_eq_cost (ω : Oracle.Eye) (v : Mode z) (E : Plan a) :
    length ω v E = Firing.charge ω v E.lockup - Firing.charge ω v E.g := rfl

theorem legal_length (ω : Oracle.Eye) : Legal (@length z ω) := by
  (suffices q0 : ∀ (P : Probe) (v : Obj.El P.obj → Mode z), Plot v → ∀ (a : Obj.El P.obj → (Input.sig z).Wire), Plot a → ∀ (E : (i : Obj.El P.obj) → Plan (a i)), Plot E → Plot fun i => length ω (v i) (E i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := (Input.sig z).toKnobs
      let q18 := Space.witness (internalSpace Dyn)
      exact fun (q1 : Probe) => have q22 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Mode z) (q5 : Plot q4) => have q20 := (fun (q6 : Probe) (q7 : Obj.El (NSA.Arr q6.obj q2.obj))
        (q8 : Obj.El q6.obj → q9.Wire) (q10 : Plot q8) => have q17 := (fun (q11 : Probe) (q12 : Obj.El (NSA.Arr q11.obj q6.obj)) (q13 : (j : Obj.El q11.obj) → Plan (q8 (ieval q12 j))) (q14 : Plot q13) => have q15 := (@Plot.reindex _ _ _ _ _
        (@Plot.reindex _ _ _ _ _ q5 q6 q7) q11 q12 :); (q0 _ _ q15 _ (@Plot.reindex _ _ _ _ _ q10 q11 q12) _ q14 :) :); (@plot_fun q6 (fun i => Plan (q8 i)) (fun i x => Scale.R z.G) Card.space q18 (fun i => Card.instLawSpace) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn z.G) (fun j => length ω (q4 (ieval q7 j))) q17 :) :); (@plot_fun q2 (fun i => q9.Wire) (fun i x => Plan x → Scale.R z.G) (internalSpace Dyn) (Space.hom Card.space q18) (fun i => instLawSubtype
        fun a => Input.Active z a) (fun i x => instLawForallHom) (fun j => @length z ω (q4 j)) q20 :) :);
        (@plot_fun q1 (fun i => Mode z) (fun i x => {a : q9.Wire} → Plan a → Scale.R z.G) (internalSpace Dyn) (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.hom.{2, 1} Card.space q18)) (fun i => instLawElInternalSpaceDyn (modes z))
           (fun i x => instLawForallHom) (fun x => length ω) q22 :)); intro P v hv a ha E h)
  apply plot_reads (r := fun i =>
    Firing.invoice (v i) (E i).lockup - Firing.invoice (v i) (E i).g)
  · unfold Plan.lockup; (set_option backward.isDefEq.respectTransparency false in
                         have q3 := fun (q1 : Obj.El P.obj) => @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Firing.invoice (v q1) (Card.full (E q1) (seeAll (a q1)))) (Firing.invoice (v q1) (E q1).g)
                         have q4 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                         have q5 := @legal_auto _ _ _ q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) P
                         have q8 := fun (q6 : Obj.El P.obj) => @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader (Song.play (Firing.panel (Firing.back (v q6) (Card.full (E q6) (seeAll (a q6)))) (v q6) (Card.full (E q6)
                           (seeAll (a q6)))))) (@Reel.reader z (Bed.stage (room (v q6) (root (Card.full (E q6) (seeAll (a q6)))))) (v q6) (Song.play 0))
                         let q12 := fun (ρ : PUnit.{1}) => Frame
                         let q13 := fun (ρ : Sigma q12) => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))
                         let q14 := fun (ρ : Sigma q13) => Option ρ.1.2.K.V
                         let q15 := fun (ρ : Sigma q14) => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)
                         have q16 : (∀ (q9 : Obj.El P.obj), Transfer.Prog.Fits (Sigma q15) (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q14) q15 (tapes (Bed.stage (room
                           (v q9) (root (Card.full (E q9) (seeAll (a q9)))))) (v q9)) (Transfer.Prog.push (Sigma q13) q14 (modes z) (Transfer.Prog.push (Sigma q12) q13 (contexts z) (Transfer.Prog.push PUnit.{1} q12
                           (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage (room (v q9) (root (Card.full (E q9) (seeAll (a q9))))))) (v q9)) (Song.play (Firing.panel (Firing.back (v q9) (Card.full (E q9) (seeAll (a q9)))) (v q9)
                           (Card.full (E q9) (seeAll (a q9)))))) Oracle.Read) := fun (q9 : Obj.El P.obj) => let q10 := (Card.full (E q9) (seeAll (a q9)) :); (@Reel.reader._proof_1 z (Bed.stage (room (v q9) (root q10))) (v q9) (Song.play
                           (Firing.panel (Firing.back (v q9) q10) (v q9) q10)) :)
                         have q17 := @legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q12)))) (Transfer.Prog.push PUnit.{1} q12 (fixed Frame) Transfer.Prog.empty z.f) P
                         have q20 := fun (q18 : Obj.El P.obj) => @Bed.stage._proof_1 z (room (v q18) (root (Card.full (E q18) (seeAll (a q18)))))
                         have q24 := fun (q21 : Obj.El P.obj) => have q22 := (@room._proof_1 z (root (Card.full (E q21) (seeAll (a q21)))) :); (@Bed.pi._proof_2 z _ q22 (shelf (v q21) (root (Card.full (E q21) (seeAll (a q21))))) :)
                         have q27 := fun (q25 : Obj.El P.obj) => @room._proof_1 z (root (Card.full (E q25) (seeAll (a q25))))
                         have q28 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type 1)))
                         have q29 := @legal_auto _ _ _ q28 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) P
                         have q32 := fun (q30 : Obj.El P.obj) => @root._proof_1 z (Card.full (E q30) (seeAll (a q30)))
                         have q34 := fun (q33 : Obj.El P.obj) => @socket._proof_1 z (a q33)
                         have q35 := @Transfer.Prog.plot_read _ _ _ _ _ _ q34 (@Transfer.Prog.plot_push P _ _ _ _ _ q17 (@plot_val P _ _ _ _ a ha))
                         have q36 := @Plot.app _ _ _ _ _ _ _ _ (@Card.legal_full (abc z) z.G (stock z) P) (fun i => socket (a i)) q35
                         have q38 := fun (q37 : Obj.El P.obj) => @seeAll._proof_1 z (a q37)
                         have q39 := @Transfer.Prog.plot_read _ _ _ _ _ _ q38 (@Transfer.Prog.plot_push P _ _ _ _ _ q17 (@plot_val P _ _ _ _ a ha))
                         have q40 := @Plot.app _ _ _ _ _ _ _ _ (Plot.app q36 h) (fun i => seeAll (a i)) q39
                         have q41 := Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q17 q40
                         have q42 := @Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => root (Card.full (E i) (seeAll (a i)))) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q41)
                         have q43 := Transfer.Prog.plot_readType _ (fun ρ => FiniteEnum.Seq ρ.2) q42
                         have q44 := @Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => FiniteEnum.idx (root (Card.full (E i) (seeAll (a i))))) q17 q43
                         have q45 := @Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q27 q44
                         have q48 := fun (q46 : Obj.El P.obj) => @shelf._proof_1 z (v q46) (root (Card.full (E q46) (seeAll (a q46))))
                         have q49 := @Transfer.Prog.plot_read _ _ _ _ _ _ q48 (@Transfer.Prog.plot_push P _ _ _ _ _ (@Transfer.Prog.plot_push P _ _ _ _ v q17 hv) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q41))
                         let q50 := fun (ρ : { ρ : (_ : Sigma q12) × Type // Finite ρ.2 }) => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))
                         have q51 := @Transfer.Prog.plot_push _ _ q50 _ _ (fun i => shelf (v i) (root (Card.full (E i) (seeAll (a i))))) q45 q49
                         let q52 := fun (ρ : Sigma q12) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
                         have q53 := @Transfer.Prog.plot_push _ _ q52 _ _ (fun i => room (v i) (root (Card.full (E i) (seeAll (a i))))) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q51)
                         have q54 := @Transfer.Prog.plot_push _ _ q13 _ _ (fun i => Bed.stage (room (v i) (root (Card.full (E i) (seeAll (a i)))))) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q53)
                         let q58 := fun (ρ : (ρ : (ρ : Sigma q12) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
                         have q59 : (∀ (q55 : Obj.El P.obj), Transfer.Prog.Fits (Sigma q58) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push
                           ((ρ : (ρ : Sigma q12) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q58 (songs (room (v q55) (root (Card.full (E q55) (seeAll (a q55))))) (v q55)) (Transfer.Prog.push
                           ((ρ : Sigma q12) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push (Sigma q12) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} q12
                           (fixed Frame) Transfer.Prog.empty z.f) (v q55)) (room (v q55) (root (Card.full (E q55) (seeAll (a q55)))))) (Firing.panel (Firing.back (v q55) (Card.full (E q55) (seeAll (a q55)))) (v q55) (Card.full (E q55)
                           (seeAll (a q55))))) (tapes (Bed.stage (room (v q55) (root (Card.full (E q55) (seeAll (a q55)))))) (v q55))) := fun (q55 : Obj.El P.obj) => let q56 := (Card.full (E q55) (seeAll (a q55)) :);
                           (@Song.play._proof_1 z (room (v q55) (root q56)) (v q55) (Firing.panel (Firing.back (v q55) q56) (v q55) q56) :)
                         let q63 := fun (ρ : (ρ : Sigma q52) × Assign ρ.2) => Option ρ.1.1.2.K.V
                         have q64 : (∀ (q60 : Obj.El P.obj), Transfer.Prog.Fits ((ρ : Sigma q63) × Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.2) ρ.1.1.1.2.A) (fun ρ =>
                           Assign.panel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q63) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (HFinset (claims (abc z))) (Transfer.Prog.push ((ρ : Sigma q52) × Assign ρ.2) q63 (modes z)
                           (Transfer.Prog.push (Sigma q52) (fun ρ => Assign ρ.2) (firings (room (v q60) (root (Card.full (E q60) (seeAll (a q60)))))) (Transfer.Prog.push (Sigma q12) q52 (beds z) (Transfer.Prog.push PUnit.{1} q12
                           (fixed Frame) Transfer.Prog.empty z.f) (room (v q60) (root (Card.full (E q60) (seeAll (a q60)))))) (Firing.back (v q60) (Card.full (E q60) (seeAll (a q60))))) (v q60)) (Card.full (E q60) (seeAll (a q60)))) (songs
                           (room (v q60) (root (Card.full (E q60) (seeAll (a q60))))) (v q60))) := fun (q60 : Obj.El P.obj) => let q61 := (Card.full (E q60) (seeAll (a q60)) :);
                           (@Firing.panel._proof_1 z (room (v q60) (root q61)) (Firing.back (v q60) q61) (v q60) q61 :)
                         have q67 := fun (q65 : Obj.El P.obj) => @rack._proof_1 z (v q65) (root (Card.full (E q65) (seeAll (a q65))))
                         have q68 := @Transfer.Prog.plot_read _ _ _ _ _ _ q67 (@Transfer.Prog.plot_push P _ _ _ _ _ (@Transfer.Prog.plot_push P _ _ _ _ v q17 hv) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q41))
                         have q69 := @Transfer.Prog.plot_push _ _ (fun ρ => Assign ρ.2) _ _ (fun i => Firing.back (v i) (Card.full (E i) (seeAll (a i)))) q53 q68
                         have q70 := Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (Transfer.Prog.plot_push _ q63 q69 hv) q40
                         have q71 := Transfer.Prog.plot_push _ (fun ρ => Option ρ.2.K.V) q17 hv
                         have q72 := @Transfer.Prog.plot_push _ _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) _ _ (fun i => room (v i) (root (Card.full (E i) (seeAll (a i))))) q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q51)
                         have q73 := @Transfer.Prog.plot_push _ _ q58 _ _ (fun i => Firing.panel (Firing.back (v i) (Card.full (E i) (seeAll (a i)))) (v i) (Card.full (E i) (seeAll (a i)))) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q70)
                         have q74 := @Transfer.Prog.plot_push _ _ q15 _ _ (fun i => Song.play (Firing.panel (Firing.back (v i) (Card.full (E i) (seeAll (a i)))) (v i) (Card.full (E i) (seeAll (a i))))) (Transfer.Prog.plot_push _ q14 q54 hv)
                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q73)
                         let q75 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ
                         have q76 := @Transfer.Prog.plot_push _ _ q75 _ _ (fun i => Reel.reader (Song.play (Firing.panel (Firing.back (v i) (Card.full (E i) (seeAll (a i)))) (v i) (Card.full (E i) (seeAll (a i)))))) q5
                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q74)
                         have q79 := fun (q77 : Obj.El P.obj) => @Reel.reader._proof_1 z (Bed.stage (room (v q77) (root (Card.full (E q77) (seeAll (a q77)))))) (v q77) (Song.play 0)
                         have q82 := fun (q80 : Obj.El P.obj) => @Song.play._proof_1 z (room (v q80) (root (Card.full (E q80) (seeAll (a q80))))) (v q80) 0
                         have q85 := fun (q83 : Obj.El P.obj) => @Song.instZero._proof_1 z (room (v q83) (root (Card.full (E q83) (seeAll (a q83))))) (v q83)
                         have q86 := Transfer.Prog.plot_push _ q58 q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q72)
                         have q87 := @Transfer.Prog.plot_push _ _ q15 _ _ (fun i => Song.play 0) (Transfer.Prog.plot_push _ q14 q54 hv) (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 q86)
                         have q88 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun (i : Obj.El P.obj) => @Reel.reader z (Bed.stage (room (v i) (root (Card.full (E i) (seeAll (a i)))))) (v i) (Song.play 0)) q76
                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q87)
                         have q89 := @Transfer.Prog.plot_push _ _ q75 _ _ (fun i => Firing.invoice (v i) (Card.full (E i) (seeAll (a i)))) q5 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q88)
                         have q92 := fun (q90 : Obj.El P.obj) => @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader (Song.play (Firing.panel (Firing.back (v q90) (E q90).g) (v q90) (E q90).g))) (@Reel.reader z (Bed.stage
                           (room (v q90) (root (E q90).g))) (v q90) (Song.play 0))
                         have q95 := fun (q93 : Obj.El P.obj) => @Reel.reader._proof_1 z (Bed.stage (room (v q93) (root (E q93).g))) (v q93) (Song.play (Firing.panel (Firing.back (v q93) (E q93).g) (v q93) (E q93).g))
                         have q98 := fun (q96 : Obj.El P.obj) => @Bed.stage._proof_1 z (room (v q96) (root (E q96).g))
                         have q101 := fun (q99 : Obj.El P.obj) => @Bed.pi._proof_2 z _ (@room._proof_1 z (root (E q99).g)) (shelf (v q99) (root (E q99).g))
                         have q103 := fun (q102 : Obj.El P.obj) => @room._proof_1 z (root (E q102).g)
                         have q105 := fun (q104 : Obj.El P.obj) => @root._proof_1 z ((E q104).g)
                         have q106 := @Plot.app _ _ _ _ _ _ _ _ (@Card.legal_g (abc z) z.G (stock z) P) (fun i => socket (a i)) q35
                         have q107 := Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q17 (Plot.app q106 h)
                         have q108 := @Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => root (E i).g) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q107)
                         have q109 := Transfer.Prog.plot_readType _ (fun ρ => FiniteEnum.Seq ρ.2) q108
                         have q110 := @Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => FiniteEnum.idx (root (E i).g)) q17 q109
                         have q111 := @Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q103 q110
                         have q113 := fun (q112 : Obj.El P.obj) => @shelf._proof_1 z (v q112) (root (E q112).g)
                         have q114 := @Transfer.Prog.plot_read _ _ _ _ _ _ q113 (@Transfer.Prog.plot_push P _ _ _ _ _ q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q107))
                         have q115 := @Transfer.Prog.plot_push _ _ q50 _ _ (fun i => shelf (v i) (root (E i).g)) q111 q114
                         have q116 := @Transfer.Prog.plot_push _ _ q52 _ _ (fun i => room (v i) (root (E i).g)) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q115)
                         have q117 := @Transfer.Prog.plot_push _ _ q13 _ _ (fun i => Bed.stage (room (v i) (root (E i).g))) q17 (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q116)
                         have q120 := fun (q118 : Obj.El P.obj) => @Song.play._proof_1 z (room (v q118) (root (E q118).g)) (v q118) (Firing.panel (Firing.back (v q118) (E q118).g) (v q118) (E q118).g)
                         have q123 := fun (q121 : Obj.El P.obj) => @Firing.panel._proof_1 z (room (v q121) (root (E q121).g)) (Firing.back (v q121) (E q121).g) (v q121) ((E q121).g)
                         have q125 := fun (q124 : Obj.El P.obj) => @rack._proof_1 z (v q124) (root (E q124).g)
                         have q126 := @Transfer.Prog.plot_read _ _ _ _ _ _ q125 (@Transfer.Prog.plot_push P _ _ _ _ _ q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q107))
                         have q127 := @Transfer.Prog.plot_push _ _ (fun ρ => Assign ρ.2) _ _ (fun i => Firing.back (v i) (E i).g) q116 q126
                         have q128 := Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) (Transfer.Prog.plot_push _ q63 q127 hv) (Plot.app q106 h)
                         have q129 := @Transfer.Prog.plot_push _ _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) _ _ (fun i => room (v i) (root (E i).g)) q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q101 q115)
                         have q130 := @Transfer.Prog.plot_push _ _ q58 _ _ (fun i => Firing.panel (Firing.back (v i) (E i).g) (v i) (E i).g) q129 (@Transfer.Prog.plot_read _ _ _ _ _ _ q123 q128)
                         have q131 := @Transfer.Prog.plot_push _ _ q15 _ _ (fun i => Song.play (Firing.panel (Firing.back (v i) (E i).g) (v i) (E i).g)) (Transfer.Prog.plot_push _ q14 q117 hv)
                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q120 q130)
                         have q132 := @Transfer.Prog.plot_push _ _ q75 _ _ (fun i => Reel.reader (Song.play (Firing.panel (Firing.back (v i) (E i).g) (v i) (E i).g))) q5 (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q131)
                         have q135 := fun (q133 : Obj.El P.obj) => @Reel.reader._proof_1 z (Bed.stage (room (v q133) (root (E q133).g))) (v q133) (Song.play 0)
                         have q138 := fun (q136 : Obj.El P.obj) => @Song.play._proof_1 z (room (v q136) (root (E q136).g)) (v q136) 0
                         have q141 := fun (q139 : Obj.El P.obj) => @Song.instZero._proof_1 z (room (v q139) (root (E q139).g)) (v q139)
                         have q142 := Transfer.Prog.plot_push _ q58 q129 (@Transfer.Prog.plot_read _ _ _ _ _ _ q141 q129)
                         have q143 := @Transfer.Prog.plot_push _ _ q15 _ _ (fun i => Song.play 0) (Transfer.Prog.plot_push _ q14 q117 hv) (@Transfer.Prog.plot_read _ _ _ _ _ _ q138 q142)
                         have q144 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun (i : Obj.El P.obj) => @Reel.reader z (Bed.stage (room (v i) (root (E i).g))) (v i) (Song.play 0)) q132
                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q135 q143)
                         have q145 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun i => Firing.invoice (v i) (E i).g) q89 (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q144)
                         exact @Transfer.Prog.plot_read _ _ _ _ _ _ q3 q145)
  · intro i
    rw [length_eq_cost]
    exact (Firing.reads ω _ (E i).ok_lockup).sub (Firing.reads ω _ (E i).ok)

theorem integrate (L : Lab z) (E : Plan a) :
    (L.zone E).dim = L.τ.apply fun v => length L.ω v E :=
  (L.τ.sub (legal_charge L.ω E.ok_lockup) (legal_charge L.ω E.ok)).symm

theorem integrate_leak (L : Lab z) (E F : Plan a) :
    (L.zone E).leak (L.zone F) =
      L.τ.apply fun v => ((single L.ω v).zone E).leak ((single L.ω v).zone F) := by
  simp only [HX.Zone.leak, ← zone_both]
  rw [integrate L,integrate L,← L.τ.sub (by (set_option backward.isDefEq.respectTransparency false in
                                             have q6 := @instAllLegalSubtype _ _ _ (instAllLegalEl (Input.shapes z)) (fun a => Input.Active z a)
                                             have q8 := @Card.instAllLegal (abc z) z.G (stock z) (socket a)
                                             exact fun (q1 : Probe) => have q9 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Mode z) (q5 : Plot q4) => have q7 := (Plot.app (Plot.app
                                               (@legal_length z L.ω q2) q5) (@legal_auto _ _ _ q6 a q2) :); (Plot.app q7 (@legal_auto _ _ _ q8 E q2) :) :);
                                               (@plot_fun q1 (fun i => Mode z) (fun i x => Scale.R z.G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (modes z)) (fun i x =>
                                                  Scale.instLawRWitnessInternalSpaceDyn z.G) (fun i v => length L.ω v E) q9 :))) (by 
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q6 := @instAllLegalSubtype _ _ _ (instAllLegalEl (Input.shapes z)) (fun a => Input.Active z a)
                                                        have q8 := @Card.instAllLegal (abc z) z.G (stock z) (socket a)
                                                        exact fun (q1 : Probe) => have q10 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Mode z) (q5 : Plot q4) => have q7 := (Plot.app (Plot.app
                                                          (@legal_length z L.ω q2) q5) (@legal_auto _ _ _ q6 a q2) :); (Plot.app q7 (@legal_auto _ _ _ q8 (Plan.both E F) q2) :) :);
                                                          (@plot_fun q1 (fun i => Mode z) (fun i x => Scale.R z.G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (modes z)) (fun i x =>
                                                             Scale.instLawRWitnessInternalSpaceDyn z.G) (fun i v => length L.ω v (Plan.both E F)) q10 :)))]
  rfl

end Lab

/-- Local at a hot place. -/
abbrev localAt (v : z.loc) := Lab.single Oracle.master (hot z v)

abbrev ambient := Lab.hot

theorem ambient_dim (E : Plan a) :
    ((ambient z).zone E).dim =
      reval (cloud z) fun v => Lab.length Oracle.master (hot z v) E :=
  Lab.integrate _ _

/-- Compare integrated zones by local comparison: leak integrates. -/
theorem ambient_le {E F : Plan a}
    (h : ∀ v, (localAt v).zone E ≤ (localAt v).zone F) :
    (ambient z).zone E ≤ (ambient z).zone F := by
  rw [← HX.Zone.leak_eq_zero, Lab.integrate_leak]
  change reval (cloud z) (fun v => ((localAt v).zone E).leak ((localAt v).zone F)) = 0
  simp [HX.Zone.leak_eq_zero.mpr (h _)]

theorem ambient_eq {E F : Plan a}
    (h : ∀ v, (localAt v).zone E = (localAt v).zone F) :
    (ambient z).zone E = (ambient z).zone F :=
  le_antisymm (ambient_le fun v => (h v).le) (ambient_le fun v => (h v).ge)
