-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Rack
public import OAI.NumberTheory.EllipticRank.FQ.Press.Shear

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

variable {z : Input} {x y : Bed z} (ω : Oracle.Eye) (v : Mode z)
variable {s : HFinset (keys (abc z))} {g h : Guard (abc z)}

namespace Firing

def back (g : Guard (abc z)) := rack v (root g)

theorem free_back (hg : (stock z).Ok g) : (back v g).Free ω v (root g) :=
  free_rack ω _ _ (fits_root hg)

/-- Price guard via assignment on support. -/
def charge (g : Guard (abc z)) :=
  ((back v g).panel v g).price ω

def invoice (g : Guard (abc z)) :=
  ((back v g).panel v g).reader

theorem reads (hg : (stock z).Ok g) : Reads z ω (invoice v g) (charge ω v g) :=
  (good_panel _ _ (free_back ω v hg).ok.1 hg).reads _

set_option maxRecDepth 100000 in
theorem legal_charge :
    Legal (fun (v : Mode z) g (_ : (stock z).Ok g) => charge ω v g) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Mode z), Plot x → ∀ (x_1 : Obj.El ↑I → Guard (abc z)), Plot x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Budget.Ok (stock z) (x_1 i)), Plot x_2 → Plot fun i => charge ω (x i) (x_1 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun P v hv g hg h hh => (?_ : Plot fun i => charge ω (v i) (g i))
  exact plot_reads (r := fun i => invoice (v i) (g i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                            have q3 := fun (q1 : Obj.El P.obj) => @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader (Song.play (panel (back (v q1) (g q1)) (v q1) (g q1)))) (@Reel.reader z
                                                              (Bed.stage (room (v q1) (root (g q1)))) (v q1) (Song.play 0))
                                                            have q4 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                            have q5 := @legal_auto _ _ _ q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) P
                                                            have q8 := fun (q6 : Obj.El P.obj) => @Reel.reader._proof_1 z (Bed.stage (room (v q6) (root (g q6)))) (v q6) (Song.play (panel (back (v q6) (g q6)) (v q6) (g q6)))
                                                            let q9 := fun (ρ : PUnit.{1}) => Frame
                                                            have q10 := @legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q9)))) (Transfer.Prog.push PUnit.{1} q9 (fixed Frame) Transfer.Prog.empty z.f) P
                                                            have q13 := fun (q11 : Obj.El P.obj) => @Bed.stage._proof_1 z (room (v q11) (root (g q11)))
                                                            have q16 := fun (q14 : Obj.El P.obj) => @Bed.pi._proof_2 z _ (@room._proof_1 z (root (g q14))) (shelf (v q14) (root (g q14)))
                                                            have q18 := fun (q17 : Obj.El P.obj) => @room._proof_1 z (root (g q17))
                                                            have q19 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type 1)))
                                                            have q20 := @legal_auto _ _ _ q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) P
                                                            have q22 := fun (q21 : Obj.El P.obj) => @root._proof_1 z (g q21)
                                                            have q23 := @Transfer.Prog.plot_read _ _ _ _ _ _ q22 (@Transfer.Prog.plot_push P _ _ _ _ g q10 hg)
                                                            have q24 := @Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => root (g i)) q20 q23
                                                            have q25 := Transfer.Prog.plot_readType _ (fun ρ => FiniteEnum.Seq ρ.2) q24
                                                            have q26 := @Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => FiniteEnum.idx (root (g i))) q10 q25
                                                            have q27 := @Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q18 q26
                                                            have q29 := fun (q28 : Obj.El P.obj) => @shelf._proof_1 z (v q28) (root (g q28))
                                                            have q30 := @Transfer.Prog.plot_read _ _ _ _ _ _ q29 (@Transfer.Prog.plot_push P _ _ _ _ _ (@Transfer.Prog.plot_push P _ _ _ _ v q10 hv) q23)
                                                            have q31 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) _ _ (fun i => shelf (v i) (root (g i))) q27 q30
                                                            let q32 := fun (ρ : Sigma q9) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
                                                            have q33 := @Transfer.Prog.plot_push _ _ q32 _ _ (fun i => room (v i) (root (g i))) q10 (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q31)
                                                            let q34 := fun (ρ : Sigma q9) => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))
                                                            have q35 := @Transfer.Prog.plot_push _ _ q34 _ _ (fun i => Bed.stage (room (v i) (root (g i)))) q10 (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q33)
                                                            have q36 := Transfer.Prog.plot_push _ (fun ρ => Option ρ.1.2.K.V) q35 hv
                                                            have q39 := fun (q37 : Obj.El P.obj) => @Song.play._proof_1 z (room (v q37) (root (g q37))) (v q37) (panel (back (v q37) (g q37)) (v q37) (g q37))
                                                            have q42 := fun (q40 : Obj.El P.obj) => @panel._proof_1 z (room (v q40) (root (g q40))) (back (v q40) (g q40)) (v q40) (g q40)
                                                            have q44 := fun (q43 : Obj.El P.obj) => @rack._proof_1 z (v q43) (root (g q43))
                                                            have q45 := @Transfer.Prog.plot_read _ _ _ _ _ _ q44 (@Transfer.Prog.plot_push P _ _ _ _ _ (@Transfer.Prog.plot_push P _ _ _ _ v q10 hv) q23)
                                                            have q46 := @Transfer.Prog.plot_push _ _ (fun ρ => Assign ρ.2) _ _ (fun i => back (v i) (g i)) q33 q45
                                                            have q47 := Transfer.Prog.plot_push _ (fun ρ => Option ρ.1.1.2.K.V) q46 hv
                                                            have q48 := Transfer.Prog.plot_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q47 hg
                                                            let q49 := fun (ρ : (ρ : (ρ : Sigma q9) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
                                                            have q50 := Transfer.Prog.plot_push _ (fun ρ => Option ρ.2.K.V) q10 hv
                                                            have q51 := @Transfer.Prog.plot_push _ _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) _ _ (fun i => room (v i) (root (g i))) q50
                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q31)
                                                            have q52 := @Transfer.Prog.plot_push _ _ q49 _ _ (fun i => panel (back (v i) (g i)) (v i) (g i)) q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q48)
                                                            let q53 := fun (ρ : (ρ : Sigma q34) × Option ρ.1.2.K.V) => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)
                                                            have q54 := @Transfer.Prog.plot_push _ _ q53 _ _ (fun i => Song.play (panel (back (v i) (g i)) (v i) (g i))) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q52)
                                                            have q55 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → ℝ) _ _ (fun i => Reel.reader (Song.play (panel (back (v i) (g i)) (v i) (g i)))) q5
                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q54)
                                                            have q58 := fun (q56 : Obj.El P.obj) => @Reel.reader._proof_1 z (Bed.stage (room (v q56) (root (g q56)))) (v q56) (Song.play 0)
                                                            have q61 := fun (q59 : Obj.El P.obj) => @Song.play._proof_1 z (room (v q59) (root (g q59))) (v q59) 0
                                                            have q64 := fun (q62 : Obj.El P.obj) => @Song.instZero._proof_1 z (room (v q62) (root (g q62))) (v q62)
                                                            have q65 := Transfer.Prog.plot_push _ q49 q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q51)
                                                            have q66 := @Transfer.Prog.plot_push _ _ q53 _ _ (fun i => Song.play 0) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q65)
                                                            have q67 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun (i : Obj.El P.obj) => @Reel.reader z (Bed.stage (room (v i) (root (g i)))) (v i) (Song.play 0)) q55
                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q66)
                                                            exact @Transfer.Prog.plot_read _ _ _ _ _ _ q3 q67)) (fun i => reads ω _ (h i))

variable {ω v} {p : Firing x} {q : Firing y}

/-- DPI: assignment free on support gives maximum price. -/
theorem Free.max (hp : p.Free ω v s) (hq : q.Ok ω v)
    (hg : (stock z).Ok g) (hs : root g ≤ s) :
    (q.panel v g).price ω ≤ (p.panel v g).price ω := by
  obtain ⟨f,d,e⟩ := hp.lifts q hq
  rw [← panel_agree v e hs, panel_pre]
  exact Song.dpi ω d (p.good_panel v hp.ok.1 hg)

theorem Ok.le (hp : p.Ok ω v) (hg : (stock z).Ok g) :
    (p.panel v g).price ω ≤ charge ω v g :=
  (free_back ω v hg).max hp hg le_rfl

theorem Free.charge_eq (hp : p.Free ω v s) (hg : (stock z).Ok g)
    (hs : root g ≤ s) :
    charge ω v g = (p.panel v g).price ω :=
  le_antisymm (hp.max (free_back ω v hg).ok hg hs) (hp.ok.le hg)

variable (ω v)

theorem compare (hg : (stock z).Ok g) (hh : (stock z).Ok h)
    (e : ∀ (x : Bed z) (p : Firing x), p.panel v g ≤ p.panel v h) :
    charge ω v g ≤ charge ω v h :=
  have hp := (free_back ω v hg).ok
  ((good_panel _ _ hp.1 hg).mono ω (good_panel _ _ hp.1 hh) (e _ (back v g))).trans
    (hp.le hh)

theorem empty : charge ω v ⊥ = 0 := by
  unfold charge
  rw [show (back v ⊥).panel v ⊥ = 0 from by (suffices q0 : ∀ (capture : Frame), ∀ (x5 : Option capture.K.V), ∀ (x6 : @Finite (@FiniteEnum.Seq (Alphabet.Key (letters capture)) (roots ∅))), @Eq (@Test (Clock.ports capture.K x5) (@Slab.A
                                               (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@FiniteEnum.Seq
                                               (Alphabet.Key (letters capture)) (roots ∅)) (@Fintype.ofFinite (@FiniteEnum.Seq (Alphabet.Key (letters capture)) (roots ∅)) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq
                                               (roots ∅)⟩, x6⟩, tray x5 (roots ∅)⟩)) (tray x5 (roots ∅))))) (@Assign.panel capture (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@FiniteEnum.Seq
                                               (Alphabet.Key (letters capture)) (roots ∅)) (@Fintype.ofFinite (@FiniteEnum.Seq (Alphabet.Key (letters capture)) (roots ∅)) (Bed.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, FiniteEnum.Seq
                                               (roots ∅)⟩, x6⟩, tray x5 (roots ∅)⟩)) (tray x5 (roots ∅))) (racked x5 (roots ∅)) x5 ∅) 0 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q7 := claims (abc z)
                                                let q8 := HFinset q7
                                                let q9 : (Obj.El (HFinset (keys (abc z)))) := root ⊥
                                                let q21 := FiniteEnum.idx q9
                                                let q26 := room v q9
                                                have q28 := @Bed.pi._proof_2 z _ (@room._proof_1 z q9) (shelf v q9)
                                                have q39 := @room._proof_1 z q9
                                                have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                                  (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                  (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
                                                  (fun i => letters (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q12 :);
                                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q4.run i))))
                                                  (@Transfer.Prog.models_empty q4.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Claim (letters (q2
                                                  (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q12) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@HFinset.instEmptyCollectionEl._proof_1 q7) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q8 _ ⊥ _ (fun i => ∅) q10 q16 :);
                                                  have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z ⊥) _ q17 :); have q19 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (keys
                                                  (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) q9 (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q4.run i)))⟩)
                                                  (fun i => roots ∅) q14 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ q21 _ (fun (i : ShelfModel.Sample) => FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q4.run i)))) (roots ∅)) (@Transfer.Prog.models_empty q4.stage) q20 :);
                                                  have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q22 :); have q52 := (fun (q24 : Reidx q4.stage) (q25 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (A := Alphabet.Key
                                                  (letters (q2 (q4.run (q24.run i))))) (roots ∅))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q24.run i)))
                                                  (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q4) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _
                                                  (fun i => Alphabet.Key (letters (q2 (q4.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                  (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q27))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                  (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Claim (letters (q2 (q4.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q27))) :);
                                                  have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 q7) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
                                                  (letters ρ.2))) q8 _ ⊥ _ (fun i => ∅) q27 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z ⊥) _ q32 :); have q34 := (@Transfer.Prog.models_push q24.stage
                                                  ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset (keys (abc z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) q9
                                                  (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q4.run (q24.run i))))⟩) (fun i => roots ∅) q29 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q34 :);
                                                  have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun (i : ShelfModel.Sample) => FiniteEnum.Seq (A := Alphabet.Key (letters (q2 (q4.run
                                                  (q24.run i))))) (roots ∅)) q27 q35 :); have q37 := (@Transfer.Prog.models_assumeProof q24.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push
                                                  ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21) (@room._proof_1 z q9) (fun
                                                  (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q4.run (q24.run i)))) (FiniteEnum.Seq
                                                  (A := Alphabet.Key (letters (q2 (q4.run (q24.run i))))) (roots ∅))) q25 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@shelf._proof_1 z v q9) _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ q9 _ _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ q27 (@Rep.reidx _ _ _ v q5 q6 q24)) q33) :); have q40 := (@Transfer.Prog.models_push q24.stage
                                                  ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (Arr q21 (beds z)) (Transfer.Prog.assumeProof
                                                  ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21) q39) (shelf v q9) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q24.run i))⟩, FiniteEnum.Seq
                                                  (roots ∅)⟩, q25 i⟩) (fun i => tray (q5 (q24.run i)) (roots ∅)) q37 q38 :); have q41 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                                  (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q26 (fun i => ⟨PUnit.unit, q2 (q4.run (q24.run i))⟩) (fun
                                                  (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q4.run (q24.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q24.run i))).C)) (@FiniteEnum.Seq (Alphabet.Key
                                                  (letters (q2 (q4.run (q24.run i))))) (roots ∅)) (Fintype.ofFinite (FiniteEnum.Seq (roots ∅))) (tray (q5 (q24.run i)) (roots ∅))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q40) :);
                                                  have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@rack._proof_1 z v q9) _ (@Transfer.Prog.models_push _ _ _ _ _ q9 _ _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ q27
                                                  (@Rep.reidx _ _ _ v q5 q6 q24)) q33) :); have q43 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Assign ρ.2)
                                                  (firings q26) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                  (fixed Frame) Transfer.Prog.empty z.f) q26) (back v ⊥) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                  (⟨PUnit.unit, q2 (q4.run (q24.run i))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q4.run (q24.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q24.run i))).C)) (@FiniteEnum.Seq
                                                  (Alphabet.Key (letters (q2 (q4.run (q24.run i))))) (roots ∅)) (Fintype.ofFinite (FiniteEnum.Seq (roots ∅))) (tray (q5 (q24.run i)) (roots ∅)))) (fun i => racked (q5 (q24.run i))
                                                  (roots ∅)) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q5 (q24.run i)) q43 (@Rep.reidx _ _ _ v q5 q6 q24) :);
                                                  have q45 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q8 _ ⊥ _ (fun i => ∅) q44 q31 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@panel._proof_1 z q26 (back v ⊥) v ⊥) _ q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.instZero._proof_1 z q26 v) _ (@Transfer.Prog.models_push _ _ _ _ _ q26 _ _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ v _ _ q27 (@Rep.reidx _ _ _ v q5 q6 q24)) (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q40)) :); have q48 := (Transfer.tr_eq _ _ (panel
                                                  (back v ⊥) v ⊥) _ _ _ q46 q47 :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 _ (q5 (q24.run q49)) (q25 q49) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q48 q50) :) :);
                                                  (Transfer.dischargeProof _ _ _ (id (@room._proof_1 z q9)) _ (Transfer.tr_fact (IsHFinite q21) _ q23) q52 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q56 :)
                                                exact Transfer.doneClose _ _ q58); clear v empty; intro capture v capture); simp, Song.price_zero]

theorem mono (hh : (stock z).Ok h) (l : g ≤ h) :
    charge ω v g ≤ charge ω v h := by
  apply compare _ _ (hh.down l) hh
  (suffices q0 : ∀ (capture : Frame) {g h : Finset (Alphabet.Claim (letters capture))}, (∀ ⦃i : Alphabet.Claim (letters capture)⦄, i ∈ g → i ∈ h) → ∀ (v : Option capture.K.V) (x : Slab (Catalog.Sym (Catalog.tokens capture.C)))
     (p : Assign x), Assign.panel p v g ≤ Assign.panel p v h from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := claims (abc z)
      let q14 := HFinset q8
      have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
        (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
        Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q86 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Claim (letters (q2 (q11.run i))))) (q13 : Rep q11.stage g q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q11))) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run i))))
        (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :); have q85 := (fun (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters
        (q2 (q11.run (q19.run i)))))) (q21 : Rep q19.stage h q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
        (Rep.reidx q3 q11) q19) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run
        (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q24 :); have q39 := (fun (q26 : Obj.El q8) (q27 : Reidx q19.stage)
        (q28 : (i : ShelfModel.Sample) → Alphabet.Claim (letters (q2 (q11.run (q19.run (q27.run i)))))) (q29 : Rep q27.stage q26 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
        letters (q2 (q11.run (q19.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q11) q19) q27))) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run (q19.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ g _ (fun i => q12 (q19.run (q27.run i))) q32 (@Rep.reidx _ q14 _ g _ (@Rep.reidx _ q14 _ g q12 q13 q19) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q8 _ q26 _ q28 q33 q29 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ h _ (fun i => q20 (q27.run i)) q32
        (@Rep.reidx _ q14 _ h q20 q21 q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q8 _ q26 _ q28 q36 q29 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q37 :);
        (Transfer.tr_arrow _ _ _ _ q35 q38 :) :); have q40 := (Transfer.tr_all q8 _ (fun ⦃i⦄ => i ∈ g → i ∈ h) (fun i ⦃i_1⦄ => i_1 ∈ q12 (q19.run i) → i_1 ∈ q20 i) q25 q39 :); have q84 := (fun (q41 : Reidx q19.stage)
        (q42 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Claim (letters (q2 (q11.run (q19.run (q41.run i)))))⦄, i_1 ∈ q12 (q19.run (q41.run i)) → i_1 ∈ q20 (q41.run i)) => have q82 := (fun (q43 : Reidx q41.stage)
        (q44 : (i : ShelfModel.Sample) → Option (q2 (q11.run (q19.run (q41.run (q43.run i))))).K.V) (q45 : Rep q43.stage v q44) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q19) q41) q43 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q19.run (q41.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q46 :); have q48 := (Transfer.Prog.rep_readType _
        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q47 :); have q77 := (fun (q49 : Bed z) (q50 : Reidx q43.stage) (q51 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q11.run (q19.run (q41.run (q43.run
        (q50.run i)))))).C))) (q52 : Rep q50.stage q49 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q19.run (q41.run (q43.run (q50.run i))))))
        (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ z.f _ q46 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q49 _ q51 q53 q52 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q54 :); have q66 := (Rep.reidx (@Rep.reidx _ q14 _ g _ (@Rep.reidx _ q14 _ g _ (@Rep.reidx _ q14 _ g q12 q13 q19) q41) q43) q50 :); have q75 := (fun
        (q56 : Firing q49) (q57 : Reidx q50.stage) (q58 : (i : ShelfModel.Sample) → Assign (q51 (q57.run i))) (q59 : Rep q57.stage q56 q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q11.run (q19.run (q41.run (q43.run (q50.run (q57.run i))))))) (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q46 q50) q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) (modes z) _ v _ (fun i => q44 (q50.run (q57.run i))) q60 (Rep.reidx (@Rep.reidx _ _ _ v q44 q45 q50) q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
        (beds z) _ q49 _ (fun i => q51 (q57.run i)) q61 (@Rep.reidx _ _ _ q49 q51 q52 q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q49 _ (fun i => q51 (q57.run i)) q60
        (@Rep.reidx _ _ _ q49 q51 q52 q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings q49) _ q56 _ q58 q63 q59 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _
        (fun i => q44 (q50.run (q57.run i))) q64 (Rep.reidx (@Rep.reidx _ _ _ v q44 q45 q50) q57) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q14 _ g _ (fun i => q12 (q19.run (q41.run
        (q43.run (q50.run (q57.run i)))))) q65 (Rep.reidx q66 q57) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@panel._proof_1 z q49 q56 v g) _ q67 :); have q69 := (@Transfer.Prog.models_push q57.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q49 v) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q49) (panel q56 v g) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q19.run (q41.run (q43.run (q50.run (q57.run i))))))⟩, q44 (q50.run
        (q57.run i))⟩, q51 (q57.run i)⟩) (fun i => Assign.panel (q58 i) (q44 (q50.run (q57.run i))) (q12 (q19.run (q41.run (q43.run (q50.run (q57.run i))))))) q62 q68 :); have q70 := (Rep.reidx (@Rep.reidx _ q14 _ h _
        (@Rep.reidx _ q14 _ h _ (@Rep.reidx _ q14 _ h q20 q21 q41) q43) q50) q57 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q14 _ h _ (fun i => q20 (q41.run (q43.run (q50.run
        (q57.run i))))) q65 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@panel._proof_1 z q49 q56 v h) _ q71 :); have q73 := (@Transfer.Prog.models_push q57.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs q49 v) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q49 v) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q49) (panel q56 v g)) (panel q56 v h) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q19.run (q41.run (q43.run (q50.run (q57.run i))))))⟩, q44 (q50.run
        (q57.run i))⟩, q51 (q57.run i)⟩, Assign.panel (q58 i) (q44 (q50.run (q57.run i))) (q12 (q19.run (q41.run (q43.run (q50.run (q57.run i))))))⟩) (fun i => Assign.panel (q58 i) (q44 (q50.run (q57.run i))) (q20 (q41.run (q43.run (q50.run
        (q57.run i)))))) q69 q72 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q73 :) :); (@Transfer.tr_all q50.stage (firings q49) (fun i => Assign (q51 i)) (fun p => panel p v g ≤ panel p v h) (fun i p => Assign.panel p (q44
        (q50.run i)) (q12 (q19.run (q41.run (q43.run (q50.run i))))) ≤ Assign.panel p (q44 (q50.run i)) (q20 (q41.run (q43.run (q50.run i))))) q55 q75 :) :); have q78 := (Transfer.tr_all (beds z) _ (fun x =>
        ∀ (p : Firing x), panel p v g ≤ panel p v h) (fun i x => ∀ (p : Assign x), Assign.panel p (q44 i) (q12 (q19.run (q41.run (q43.run i)))) ≤ Assign.panel p (q44 i) (q20 (q41.run (q43.run i)))) q48 q77 :); have q80 := (fun
        (q79 : ShelfModel.Sample) => q0 _ (q42 (q43.run q79)) (q44 q79) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q78 q80) :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q11) q19) q41))) q82 :) :); (Transfer.dischargeProof _ _ _ l _ q40 q84 :) :);
        (Transfer.discharge _ _ q14 _ _ q18 q85 :) :); (Transfer.discharge _ _ q14 _ _ q10 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q87 :)
      exact Transfer.doneClose _ _ q89); clear v g h mono hh l; intro capture g h l v); intros; exact Assign.panel_mono _ _ _ _ l

end Firing

set_option maxHeartbeats 4000000 in
def Equal {v : Mode z} (t u : Song x v) := Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (fun ρ => Ties
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (songs x v)
  (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))
  (delta% ρ.2).A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t) u)

variable {v}

theorem price_eq {t u : Song x v} (ht : t.Good) (hu : u.Good) (e : Equal t u) :
    t.price ω = u.price ω :=
  le_antisymm (ht.mono ω hu (by (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t u : Test (Clock.ports capture.K v) x.A}, Ties t u → t ≤ u from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q17 := songs x v
                                    have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                      (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q47 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C)))
                                      (q9 : Rep q7.stage x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                      (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :);
                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                      (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q46 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run i)))).K (q5 (q7.run
                                      (q14.run i)))) (q8 (q14.run i)).A) (q16 : Rep q14.stage t q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
                                      (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run
                                      (q14.run i))) q18 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8
                                      (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q20 :); have q45 := (fun (q22 : Reidx q14.stage)
                                      (q23 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run (q22.run i))))).K (q5 (q7.run (q14.run (q22.run i))))) (q8 (q14.run (q22.run i))).A) (q24 : Rep q22.stage u q23) =>
                                      have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run
                                      (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _
                                      (fun i => q8 (q14.run (q22.run i))) q28 (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q17 _ t _ (fun i =>
                                      q15 (q22.run i)) q29 (@Rep.reidx _ q17 _ t q15 q16 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q17 _ u _ q23 q30 q24 :);
                                      have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Ties ρ.1.2 ρ.2) _ _ q31 :); have q44 := (fun (q33 : Reidx q22.stage) (q34 : ∀ (i : ShelfModel.Sample), Ties (q15 (q22.run (q33.run i))) (q23
                                      (q33.run i))) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run (q22.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage)
                                      (@Rep.reidx _ _ _ z.f _ q25 q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q22.run (q33.run i))))) q35 (Rep.reidx q27 q33) :);
                                      have q37 := (Rep.reidx (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8
                                      (q14.run (q22.run (q33.run i)))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q17 _ t _ (fun i => q15 (q22.run (q33.run i))) q38
                                      (@Rep.reidx _ q17 _ t _ (@Rep.reidx _ q17 _ t q15 q16 q22) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q17 _ u _ (fun i => q23
                                      (q33.run i)) q39 (@Rep.reidx _ q17 _ u q23 q24 q33) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q43 := (Transfer.finish _ _ q41 (fun (q42 : ShelfModel.Sample) =>
                                      q0 _ (q34 q42)) :); (Transfer.doneBase q33.stage _ q43 :) :); (Transfer.dischargeProof _ _ _ e _ q32 q44 :) :); (Transfer.discharge _ _ q17 _ _ q21 q45 :) :);
                                      (Transfer.discharge _ _ q17 _ _ q13 q46 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                      (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q47 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                      (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q51 :)
                                    exact Transfer.doneClose _ _ q53); clear x v price_eq t u ht hu e; intro capture v x t u e); exact e.le))
    (hu.mono ω ht (by (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t u : Test (Clock.ports capture.K v) x.A}, Ties t u → u ≤ t from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q17 := songs x v
                          have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
                            (q6 : Rep q4.stage v q5) => have q47 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
                            have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab
                            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q46 := (fun
                            (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run i)))).K (q5 (q7.run (q14.run i)))) (q8 (q14.run i)).A) (q16 : Rep q14.stage t q15) =>
                            have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
                            (Rep.reidx q3 q4) q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run i))) q18 (@Rep.reidx _ _ _ v _
                            (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :);
                            have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q20 :); have q45 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run
                            (q7.run (q14.run (q22.run i))))).K (q5 (q7.run (q14.run (q22.run i))))) (q8 (q14.run (q22.run i))).A) (q24 : Rep q22.stage u q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q22 :);
                            have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx
                            (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q22.run i)))) q26 q27 :);
                            have q29 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8 (q14.run (q22.run i))) q28 (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22) :);
                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q17 _ t _ (fun i => q15 (q22.run i)) q29 (@Rep.reidx _ q17 _ t q15 q16 q22) :);
                            have q31 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q17 _ u _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Ties ρ.1.2 ρ.2) _ _ q31 :);
                            have q44 := (fun (q33 : Reidx q22.stage) (q34 : ∀ (i : ShelfModel.Sample), Ties (q15 (q22.run (q33.run i))) (q23 (q33.run i))) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                            (fun i => q2 (q4.run (q7.run (q14.run (q22.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.f _ q25 q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
                            (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q22.run (q33.run i))))) q35 (Rep.reidx q27 q33) :); have q37 := (Rep.reidx (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22) q33 :);
                            have q38 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8 (q14.run (q22.run (q33.run i)))) q36 q37 :); have q39 := (Transfer.Prog.models_push _
                            (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q17 _ u _ (fun i => q23 (q33.run i)) q38 (@Rep.reidx _ q17 _ u q23 q24 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Test
                            (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q17 _ t _ (fun i => q15 (q22.run (q33.run i))) q39 (@Rep.reidx _ q17 _ t _ (@Rep.reidx _ q17 _ t q15 q16 q22) q33) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                            ρ.1.2 ≤ ρ.2) _ _ q40 :); have q43 := (Transfer.finish _ _ q41 (fun (q42 : ShelfModel.Sample) => q0 _ (q34 q42)) :); (Transfer.doneBase q33.stage _ q43 :) :); (Transfer.dischargeProof _ _ _ e _ q32 q44 :) :);
                            (Transfer.discharge _ _ q17 _ _ q21 q45 :) :); (Transfer.discharge _ _ q17 _ _ q13 q46 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q47 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                            (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q51 :)
                          exact Transfer.doneClose _ _ q53); clear x v price_eq t u ht hu e; intro capture v x t u e); exact e.ge))
