-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical

lemma row_inj {I : NSA.Obj} (S : HFinset I) : Function.Injective (rowList S) := by
  intro i j e
  (suffices q0 : ∀ {I : Type u_1} (S : Finset I) ⦃i j : Fin (Finset.card S)⦄, (fun i => (DFunLike.coe (Equiv.symm (Finset.equivFin S)) i).val) i = (fun i => (DFunLike.coe (Equiv.symm (Finset.equivFin S)) i).val) j → i = j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := Rows S
      let q22 := rowList S
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) (HFinset I) _ S _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i =>
        Finset.card (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q44 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Fin (Finset.card (q5
        (q12.run i)))) (q14 : Rep q12.stage i q13) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q12)) (@Rep.reidx _ _ _ S q5 q6 q12)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q5
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q43 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Fin (Finset.card (q5
        (q12.run (q19.run i))))) (q21 : Rep q19.stage j q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q12.run (q19.run i))))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => q5 (q12.run (q19.run i))) q23 (Rep.reidx
        (Rep.reidx q6 q12) q19) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q5 (q12.run
        (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15 _
        (fun i => Fin (Finset.card (q5 (q12.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q12.run
        (q19.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@rowList._proof_1 I S) _ q24 :); have q31 := (@Transfer.Prog.models_push q19.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr q15 I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q15) I) q22 (fun i => ⟨⟨PUnit.unit, Fin (Finset.card (q5 (q12.run (q19.run i))))⟩, q2 (q4.run (q12.run (q19.run i)))⟩) (fun i i_1 => (DFunLike.coe (Equiv.symm (Finset.equivFin (q5
        (q12.run (q19.run i))))) i_1).val) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q15 _ i _ (fun i => q13 (q19.run i)) q31 (Rep.reidx q14 q19) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q15 I q22 i) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q15 _ j _ q20 q31 q21 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q15 I q22 j) _ q34 :);
        have q36 := (Transfer.tr_eq _ _ (ieval q22 i) (ieval q22 j) _ _ q33 q35 :); have q42 := (fun (q37 : Reidx q19.stage) (q38 : ∀ (i : ShelfModel.Sample), (DFunLike.coe (Equiv.symm (Finset.equivFin (q5 (q12.run (q19.run (q37.run i))))))
        (q13 (q19.run (q37.run i)))).val = (DFunLike.coe (Equiv.symm (Finset.equivFin (q5 (q12.run (q19.run (q37.run i)))))) (q20 (q37.run i))).val) => have q40 := (fun (q39 : ShelfModel.Sample) => @q0 _ _ _ _ (q38 q39) :);
        have q41 := (Transfer.finish _ _ (@Transfer.tr_eq _ q15 _ i j _ _ (@Rep.reidx _ q15 _ i _ (Rep.reidx q14 q19) q37) (@Rep.reidx _ q15 _ j q20 q21 q37)) q40 :); (Transfer.doneBase q37.stage _ q41 :) :);
        (Transfer.dischargeProof _ _ _ e _ q36 q42 :) :); (Transfer.discharge _ _ q15 _ _ q18 q43 :) :); (Transfer.discharge _ _ q15 _ _ q11 q44 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :)
      exact Transfer.doneClose _ _ q49); clear I S i j e; intro I S i j e); exact S.equivFin.symm.injective (Subtype.ext e)

lemma cell_out (x : Sigil p A) (i) (k : Key letters) (g : k ∉ x.val.support) :
    cell x i k = 0 := by
  simp [Expr.mem_support] at g
  exact Subtype.ext (by simp [cell,g])

/-- Wire map from a line to an ample list; map each index to matching key if available,
restricted to selected columns. -/
def funnel (t : Rack D) (m : Line T) (P : T.ix → Prop) (hq : Legal P) :
    Arr T (span t) :=
  ⟨fun i j => if P j ∧ line t i = m j then 1 else 0, by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (Plot.app (legal_and J_1) (Plot.app (hq J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app
                                                          (legal_internal_eq J_1) (legal_auto (keys letters) J_1)) (Plot.app (legal_ieval_const (line t) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                          (plot_id J_1))))) (Plot.app (legal_ieval_const m J_1) ‹Plot x_1›))) (legal_auto 1 J_1) (legal_auto 0 J_1)⟩

lemma funnel_yes (t : Rack D) (m : Line T) (P : T.ix → Prop)
    (x : Sigil p A) (h : x.val.support ≤ t.val)
    (i j) (y : P j) (hq : Legal P) :
    ((form (line t) x).comp (funnel t m P hq)) i j = cell x i (m j) := by
  rw [MatZ.comp_entry]
  by_cases e : m j ∈ t.val
  · obtain ⟨k,w⟩ : ∃ k, line t k = m j := row_onto e
    rw [Integer.sum_eq_single k _ ?_ ?_]
    · simp [funnel,y,w,form]
    · intro k' g
      have u : line t k' ≠ m j := fun e => g (row_inj _ (e.trans w.symm))
      simp [funnel,u]
    · exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto A.ix J)) (legal_auto (span t).ix J)) (plot_proof
        fun i => A.small)) (plot_proof fun i => (span t).small)) (legal_auto (form (line t) x) J)) (legal_auto i J)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto
      (span t).ix J)) (legal_auto T.ix J)) (plot_proof fun i => (span t).small)) (plot_proof fun i => T.small)) (legal_auto (funnel t m P hq) J)) ‹Plot x_1›) (legal_auto j J))

  · rw [cell_out _ _ _ (fun s => e (h s))]
    have u (k) : line t k ≠ m j := fun z => e (by rw [←z]; exact row_mem ..)
    simp [funnel,u]

lemma funnel_no (t : Rack D) (m : Line T) (P : T.ix → Prop)
    (x : Sigil p A) (i j) (y : ¬ P j) (hq : Legal P) :
    ((form (line t) x).comp (funnel t m P hq)) i j = 0 := by
  simp [MatZ.comp_entry,funnel,y]

abbrev insertAll (t : Rack D) (m : Line T) : Arr T (span t) := funnel (hq := by exact fun I => plot_fun fun J r x a => legal_auto True J) t m (fun _ => True)

/-- Evaluation on any line factors through evaluation on an ample one. -/
lemma scan_insert (m : Line T) {t : Rack D} (x : Sigil p A)
    (s : x.val.support ≤ t.val) :
    scan m x = (scan (line t) x).comp (run h X (insertAll t m)) := by
  unfold scan; rw [←run_comp]
  exact congrArg _ (MatZ.eq_of_entries fun i j => (funnel_yes (hq := by exact fun I => plot_fun fun J r x a => legal_auto True J) _ m (fun _ => True) _ s i j trivial).symm)

instance : SemilatticeSup (Rack D) := Subtype.semilatticeSup fun _ _ => light_sup

/-- Expression support. -/
def keysOf (x : Sigil p A) : Rack D := ⟨_,x.prop.1.1⟩

lemma legal_keysOf : Legal (@keysOf D G kx C h X p) := by unfold keysOf; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_subtype_mk (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => DFinsupp.support ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
  Alphabet.Expr ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_1) (Plot.app
  (legal_port J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_val ‹Plot x_1›)))

def uses : claims letters ⟶ᵢ HFinset (keys letters) :=
  Transfer.Prog.read PUnit.{1} (fun ρ => Alphabet.Claim font → Finset (Alphabet.Key font)) (fun ρ c => DFinsupp.support c.expr) Transfer.Prog.empty (NSA.Arr (claims letters) (HFinset (keys letters))) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
       have q2 := Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims letters) _ (fun i => Alphabet.Claim font) q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ _ _)))
       have q3 := Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys letters) _ (fun i => Alphabet.Key font) q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
         (@Transfer.tr_std _ _ _)))
       have q4 := Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q3
       have q5 := Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (HFinset (keys letters)) _ (fun i => Finset (Alphabet.Key font)) q2 q4
       have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
       exact Transfer.Prog.fits _ (fun ρ => Alphabet.Claim font → Finset (Alphabet.Key font)) (fun ρ c => DFinsupp.support c.expr) _ (NSA.Arr (claims letters) (HFinset (keys letters))) _ q1 q6))

lemma uses_parse (c : Safe p) : uses c.val = (keysOf (parse c)).val := by
  change _ = (cx c.val).support
  generalize c.val = b; (suffices q0 : ∀ (b : Alphabet.Claim font), (fun c => DFinsupp.support c.expr) b = DFinsupp.support b.expr from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := claims letters
                            let q5 := HFinset (keys letters)
                            have q10 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                            have q11 := Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Claim font) q10 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                              (PUnit.{1}) _ _ _ _ _ _ q10 (@Transfer.tr_std _ _ _)))
                            have q12 := Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys letters) _ (fun i => Alphabet.Key font) q10 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                              (PUnit.{1}) _ _ _ _ _ _ q10 (@Transfer.tr_std _ _ _)))
                            have q13 := Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12
                            have q14 := Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Finset (Alphabet.Key font)) q11 q13
                            have q15 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14
                            let q16 := NSA.Arr q4 q5
                            have q17 := Transfer.Prog.fits _ (fun ρ => Alphabet.Claim font → Finset (Alphabet.Key font)) (fun ρ c => DFinsupp.support c.expr) _ q16 _ q10 q15
                            have q22 := @Expr.support._proof_1 letters (tgt (ci b)) (cx b)
                            have q39 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q4 _ (fun i => Alphabet.Claim font) (@Transfer.Prog.models_empty q1)
                              (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type 1) (GermKit.U.standard (Type 1)) _ (keys letters) _ (fun i => Alphabet.Key font) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                              (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _
                              (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Finset (Alphabet.Key font)) q6 q8 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ q17 _ (@Transfer.Prog.models_empty q1) :);
                              have q19 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 → ρ.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) (GermKit.U.standard (Type 1))
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q4) q5) uses (fun i => ⟨⟨PUnit.unit, Alphabet.Claim font⟩, Finset (Alphabet.Key font)⟩) (fun i c =>
                              DFinsupp.support c.expr) q9 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                              (@Transfer.tr_std q1 Alphabet font) :); have q37 := (fun (q2 : ShelfModel.Sample → Alphabet.Claim font) (q3 : Rep q1 b q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ b _ q2 q19 q3 :);
                              have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q5 uses b) _ q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q4 _ b _ q2 q23 q3 :);
                              have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 letters b) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => font.Target) (targets letters) _ (Claim.target b) _ (fun i =>
                              (q2 i).target) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                              (ci b) _ (fun i => (q2 i).target) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 (ci b)) _ q28 :); have q30 := (@Transfer.Prog.models_push q1
                              ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt (ci b)) (fun i => ⟨PUnit.unit, font⟩)
                              (fun i => (q2 i).target) q23 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim font) q4 _ b _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                              (cx._proof_1 b) _ q31 :); have q33 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs (tgt (ci b))) (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt (ci b))) (cx b) (fun i =>
                              ⟨⟨PUnit.unit, font⟩, (q2 i).target⟩) (fun i => (q2 i).expr) q30 q32 :); have q34 := (Transfer.tr_eq _ _ (ieval uses b) (Expr.support (cx b)) _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q33) :);
                              have q36 := (Transfer.finish _ _ q34 (fun (q35 : ShelfModel.Sample) => q0 (q2 q35)) :); (Transfer.doneBase q1 _ q36 :) :);
                              (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q37 :)
                            exact Transfer.doneClose _ _ q39); clear b; intro b); rfl

/-- All keys used by a guard. -/
def spine (g : File p) : Rack D :=
  ⟨splice g.val uses, light_splice g.prop.1 (fun c s => by
    let k : Safe p := ⟨c,g.prop.2 _ s⟩
    change D.Light (uses k.val)
    rw [uses_parse]; exact (keysOf (parse k)).prop)⟩

lemma legal_spine : Legal (@spine D G kx C h X p) := by unfold spine; exact fun I => plot_fun fun J r x a => plot_subtype_mk (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims letters)) (keys letters)) J) (plot_val ‹Plot x›))
  (legal_auto uses J)))

lemma leg {g : File p} (c : Safe p) (s : c.val ∈ g.val) : keysOf (parse c) ≤ spine g := by
  intro j m; exact mem_splice.mpr ⟨_,s,by rw [uses_parse]; exact m⟩

lemma legal_rack_sup : Legal (fun r s : Rack D => r ⊔ s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Rack D), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Rack D), Plot x_1 → Plot fun i => x i ⊔ x_1 i from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun P r hr s hs => (?_ : Plot fun i => r i ⊔ s i)
  change Plot (fun i => (r i).val ⊔ (s i).val)
  exact Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2)
          (fun ρ => Finset ρ.1.1.2) (fun ρ => ρ.1.2 ∪ ρ.2)
          (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2)
            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2)
              (legal_auto
                (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1))
                  Transfer.Prog.empty (keys letters))
                P)
              (plot_val hr))
            (plot_val hs))

lemma sol_insert (m : Line T) {g : File p} {t : Rack D}
    (s : spine g ≤ t) :
    sol m g = (run h X (insertAll t m)).preimage (sol (line t) g) :=
  sol_pre _ _ _ _ (fun c i => scan_insert m _ ((leg c i).trans s))

end OAI.NumberTheory.EllipticRank.PlateBuild
