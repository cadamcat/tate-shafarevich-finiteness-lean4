-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Gossip
public import OAI.NumberTheory.EllipticRank.XTR.Input

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

/-- Enforce exact dependence masks by wiring through them. -/
theorem route (go : Gossip V) {n : ℕˢ} (hn : n ≤ iterCap)
    {I : NSA.Obj.{0}} [Testable I] (m a b : ℕˢ → I → I) (X : I → V.Flag)
    (wx : ∀ i, (X (m 0 i)).Within 0 1) (mm : ∀ t i, m t (m t i) = m t i)
    {ε : G.R} (p : 0 < ε)
    (lm : Legal m) (la : Legal a) (lb : Legal b)
    (lx : Legal X) :
    ∃ Y : ℕˢ → I → V.Flag, Legal Y ∧ (∀ t i, (Y t i).Within 0 1) ∧
      (∀ i, Y 0 i = X (m 0 i)) ∧ (∀ t i, Y t (m t i) = Y t i) ∧
      ∀ t < n, ∀ i, (Y (t+1) i).d
        ((Y t (a t (m (t+1) i))).mid (Y t (b t (m (t+1) i)))) ≤ ε := by
  obtain ⟨Y,ly,wy,y0,h⟩ := go hn (fun t i => m t (a t i)) (fun t i => m t (b t i))
    (by exact fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (lm J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (la J_1) (Plot.app
      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
      (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (lm J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (lb J_1) (Plot.app
      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (lx J) (Plot.app (Plot.app (lm J) (legal_auto 0 J)) ‹Plot x›)) wx p
  exact ⟨fun t i => Y t (m t i), by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
                                      (Plot.app (lm J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›), fun _ _ => wy _ _, fun i => by simp [y0,mm],
    fun t i => by simp [mm], fun t l i => h t l _⟩

abbrev Draw (n : ℕˢ) (J : NSA.Obj.{0}) := HFin n ⟶ᵢ J

variable {n : ℕˢ} {J : NSA.Obj.{0}}

def peek [j : Nonempty J] (t : ℕˢ) (x : Draw n J) : J :=
  Transfer.Prog.read { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) // Nonempty (delta% (delta% (delta% (delta% ρ.1).1).1).2) } (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) // Nonempty (delta% (delta% (delta% (delta% ρ.1).1).1).2) }) =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) // Nonempty
                                                                            (delta% (delta% (delta% (delta% ρ.1).1).1).2) }) => if h : (delta% (delta% (delta% (delta% ρ.1).1).1).2) < (delta% (delta% (delta% ρ.1).1).2) then
    (delta% (delta% ρ.1).2) ⟨(delta% (delta% (delta% (delta% ρ.1).1).1).2), h⟩ else Classical.choice (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ =>
         Nonempty ρ.1.1.1.2) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) // Nonempty (delta% (delta% (delta% (delta% ρ.1).1).1).2) }), Nonempty (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2))) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2))) => Nonempty (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Nonempty (NSA.Obj.El J)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) => Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) (Draw n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) t) n) x) j) J (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _
         (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q27 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 J q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q26 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q4 (q13.run i)) → q6 (q13.run i))
         (q15 : Rep q13.stage x q14) => have q24 := (fun (q16 : Reidx q13.stage) (q17 : ∀ (i : ShelfModel.Sample), Nonempty (q6 (q13.run (q16.run i)))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ (fun i => q6 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q7 q13) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2
         (q13.run (q16.run i))) q18 (Rep.reidx (Rep.reidx q3 q13) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q5 q13) q16) :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n J) _ x _ (fun i => q14 (q16.run i)) q20 (Rep.reidx q15 q16) :); have q22 := (@Transfer.Prog.models_assumeProof q16.stage
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n J) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) t) n) x) j
         (fun i => ⟨⟨⟨⟨PUnit.unit, q6 (q13.run (q16.run i))⟩, q2 (q13.run (q16.run i))⟩, q4 (q13.run (q16.run i))⟩, q14 (q16.run i)⟩) q17 q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ =>
         if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else Classical.choice ρ.2) _ J _ q22 (Rep.reidx (Rep.reidx q7 q13) q16) :); (Transfer.doneBase q16.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ j _ (Transfer.tr_nonempty _ _
         (Rep.reidx q7 q13)) q24 :) :); (Transfer.discharge _ _ (Draw n J) _ _ q12 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
       exact Transfer.doneClose _ _ q33))

def wipe [j : Nonempty J] (t : ℕˢ) (x : Draw n J) : Draw n J :=
  Transfer.Prog.read { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) // Nonempty (delta% (delta% (delta% ρ.1).1).2) } (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) // Nonempty (delta% (delta% (delta% ρ.1).1).2) }) => Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) // Nonempty (delta% (delta% (delta% ρ.1).1).2) }) (i : Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) => if i.val < (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2) i else Classical.choice (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
         Nonempty ρ.1.1.2) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) // Nonempty (delta% (delta% (delta% ρ.1).1).2) }), Nonempty (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) => Nonempty (delta% (delta% (delta% ρ.1).1).2)) (Nonempty (NSA.Obj.El J)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Draw n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j) (Draw n J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _
         (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q30 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 J q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q29 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q4 (q13.run i)) → q6 (q13.run i))
         (q15 : Rep q13.stage x q14) => have q27 := (fun (q16 : Reidx q13.stage) (q17 : ∀ (i : ShelfModel.Sample), Nonempty (q6 (q13.run (q16.run i)))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4
         (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q13) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q6 (q13.run (q16.run i))) q18
         (Rep.reidx (Rep.reidx q7 q13) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q13.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q3 q13) q16) :); have q21 := (Transfer.Prog.models_push _
         (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw n J) _ x _ (fun i => q14 (q16.run i)) q20 (Rep.reidx q15 q16) :); have q22 := (@Transfer.Prog.models_assumeProof q16.stage
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw n J) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j
         (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q13.run (q16.run i))⟩, q6 (q13.run (q16.run i))⟩, q2 (q13.run (q16.run i))⟩, q14 (q16.run i)⟩) q17 q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (HFin n) _ (fun i => Fin (q4 (q13.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _
         (fun i => q6 (q13.run (q16.run i))) q23 (Rep.reidx (Rep.reidx q7 q13) q16) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (@Transfer.Prog.fits q16.stage
         ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2)
         (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ =>
         Fin ρ.1.1.2 → ρ.1.2) (Draw n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j) (Draw n J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q4 (q13.run (q16.run i))⟩, q6 (q13.run (q16.run i))⟩, q2 (q13.run (q16.run i))⟩, q14
         (q16.run i)⟩, q17 i⟩) q22 q25 :); (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ j _ (Transfer.tr_nonempty _ _ (Rep.reidx q7 q13)) q27 :) :); (Transfer.discharge _ _ (Draw n J) _ _ q12 q29 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
       exact Transfer.doneClose _ _ q36))

variable [Nonempty J]

@[simp] theorem wipe_idem (t) (x : Draw n J) : wipe t (wipe t x) = wipe t x := by
  (suffices q0 : ∀ {n : ℕ} {J : Type} (t : ℕ) (x : Fin n → J) [inst : Nonempty J], (fun i => if i.val < t then (fun i => if i.val < t then x i else Classical.choice (wipe._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t⟩, x⟩, inst⟩)) i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t⟩, fun i => if i.val < t then x i else Classical.choice (wipe._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t⟩, x⟩, inst⟩)⟩, inst⟩)) = fun i => if i.val < t then x i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t⟩, x⟩, inst⟩) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q6 := GermKit.U.standard Type
      let q17 := Draw n J
      let q35 := wipe t x
      let q42 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t
      let q43 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q42 q35
      have q58 := fun (q20 : ShelfModel.Stage) => have q56 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 t q21) => have q54 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20 n q23) => have q27 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q23 (@Transfer.Prog.models_empty q20) q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
        Fin (q23 i)) (@Transfer.Prog.models_empty q20) q28 :); have q52 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q20 J q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q25 q29 q26 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q51 := (fun (q32 : Reidx q20) (q33 : (i : ShelfModel.Sample) → Fin (q23 (q32.run i)) → q25 (q32.run i)) (q34 : Rep q32.stage q35 q33) =>
        have q49 := (fun (q36 : Reidx q32.stage) (q37 : ∀ (i : ShelfModel.Sample), Nonempty (q25 (q32.run (q36.run i)))) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q23 (q32.run (q36.run i)))
        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q24 q32) q36) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q25 (q32.run (q36.run i))) q38 (Rep.reidx (Rep.reidx q26 q32) q36) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q21 (q32.run (q36.run i))) q39 (Rep.reidx (Rep.reidx q22 q32) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q17 _ q35 _ (fun i => q33 (q36.run i)) q40 (Rep.reidx q34 q36) :); have q44 := (@Transfer.Prog.models_assumeProof q36.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
        Nonempty ρ.1.1.2) _ q43 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q23 (q32.run (q36.run i))⟩, q25 (q32.run (q36.run i))⟩, q21 (q32.run (q36.run i))⟩, q33 (q36.run i)⟩) q37 q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HFin n) _ (fun i => Fin (q23 (q32.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q25 (q32.run
        (q36.run i))) q45 (Rep.reidx (Rep.reidx q26 q32) q36) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q36.stage
        ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2)
        (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) q43 qi1) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q23 (q32.run (q36.run i))⟩, q25
        (q32.run (q36.run i))⟩, q21 (q32.run (q36.run i))⟩, q33 (q36.run i)⟩, q37 i⟩) q44 q47 :); (Transfer.doneBase q36.stage _ q48 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q26 q32)) q49 :) :);
        (Transfer.discharge _ _ q17 _ _ q31 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q56 :)
      have q97 := fun (q62 : ShelfModel.Stage) => have q95 := (fun (q63 : ShelfModel.Sample → ℕ) (q64 : Rep q62 t q63) => have q93 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q62 n q65) => have q69 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q65 (@Transfer.Prog.models_empty q62) q66 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
        Fin (q65 i)) (@Transfer.Prog.models_empty q62) q70 :); have q91 := (fun (q67 : ShelfModel.Sample → Type) (q68 : Rep q62 J q67) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q67 q71 q68 :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q90 := (fun (q74 : Reidx q62) (q75 : (i : ShelfModel.Sample) → Fin (q65 (q74.run i)) → q67 (q74.run i)) (q76 : Rep q74.stage x q75) =>
        have q88 := (fun (q77 : Reidx q74.stage) (q78 : ∀ (i : ShelfModel.Sample), Nonempty (q67 (q74.run (q77.run i)))) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q65 (q74.run (q77.run i)))
        (@Transfer.Prog.models_empty q77.stage) (Rep.reidx (Rep.reidx q66 q74) q77) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q67 (q74.run (q77.run i))) q79 (Rep.reidx (Rep.reidx q68 q74) q77) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q63 (q74.run (q77.run i))) q80 (Rep.reidx (Rep.reidx q64 q74) q77) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 _ x _
        (fun i => q75 (q77.run i)) q81 (Rep.reidx q76 q77) :); have q83 := (@Transfer.Prog.models_assumeProof q77.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q42 x) qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q65 (q74.run (q77.run i))⟩, q67 (q74.run (q77.run i))⟩, q63 (q74.run (q77.run i))⟩, q75
        (q77.run i)⟩) q78 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q65 (q74.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q79) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q67 (q74.run (q77.run i))) q84 (Rep.reidx (Rep.reidx q68 q74) q77) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :);
        have q87 := (@Transfer.Prog.fits q77.stage ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
        if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J))
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q42 x) qi1) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q65 (q74.run (q77.run i))⟩, q67 (q74.run (q77.run i))⟩, q63 (q74.run (q77.run i))⟩, q75
        (q77.run i)⟩, q78 i⟩) q83 q86 :); (Transfer.doneBase q77.stage _ q87 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q68 q74)) q88 :) :); (Transfer.discharge _ _ q17 _ _ q73 q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type ℕ) q95 :)
      have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q112 := (fun
        (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 q11 q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q110 := (fun
        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 t q7) => have q109 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i)) → q4 (q14.run i)) (q16 : Rep q14.stage x q15) => have q107 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), Nonempty (q4 (q14.run (q18.run i)))) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q14) q18) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q14.run (q18.run i))) q59 (Rep.reidx (Rep.reidx q5 q14) q18) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ t _ (fun i => q7 (q14.run (q18.run i))) q60 (Rep.reidx (Rep.reidx q8 q14) q18) :); have q98 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2))
        (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q42 x) qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run
        (q18.run i))⟩, q15 (q18.run i)⟩) q19 (@Transfer.Prog.models_push _ _ _ q17 q42 x _ _ q61 (@Rep.reidx _ q17 _ x q15 q16 q18)) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q98 :);
        have q100 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q42 q35 (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run
        (q18.run i))⟩) (fun (i : ShelfModel.Sample) => fun (x37 : Fin (q2 (q14.run (q18.run i)))) => @ite (q4 (q14.run (q18.run i))) (x37.val < q7 (q14.run (q18.run i))) _ (q15 (q18.run i) x37) (@Classical.choice (q4 (q14.run (q18.run i)))
        ((@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q4
        (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q7 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q15 (@Reidx.run (@Reidx.stage q1 q14) q18 i))) (q19 i)).2))) q61 q99 :);
        have q101 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ q43 qi1 (fun (i : ShelfModel.Sample) => @Sigma.mk
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩) (fun (x38 : Fin (q2 (q14.run (q18.run i)))) => @ite (q4
        (q14.run (q18.run i))) (x38.val < q7 (q14.run (q18.run i))) _ (q15 (q18.run i) x38) (@Classical.choice (q4 (q14.run (q18.run i))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q4 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q7 (@Reidx.run q1 q14 (@Reidx.run
        (@Reidx.stage q1 q14) q18 i)))) (q15 (@Reidx.run (@Reidx.stage q1 q14) q18 i))) (q19 i)).2)))) q19 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q101 :); have q105 := (fun
        (q103 : ShelfModel.Sample) => @q0 (q2 (q14.run (q18.run q103))) _ (q7 (q14.run (q18.run q103))) (q15 (q18.run q103)) (q19 q103) :); have q106 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (wipe t q35) q35 _ _ q102 q99) q105 :);
        (Transfer.doneBase q18.stage _ q106 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q5 q14)) q107 :) :); (Transfer.discharge _ _ q17 _ _ q13 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q114 :)
      exact Transfer.doneClose _ _ q116); rename_i qc0; clear n J qc0 wipe_idem t x; intro n J t x _); funext; simp; omega

@[simp] theorem wipe_step (t) (x : Draw n J) : wipe t (wipe (t+1) x) = wipe t x := by
  (suffices q0 : ∀ {n : ℕ} {J : Type} (t : ℕ) (x : Fin n → J) [inst : Nonempty J], (fun i => if i.val < t then (fun i => if i.val < t + 1 then x i else Classical.choice (wipe._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t + 1⟩, x⟩, inst⟩)) i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t⟩, fun i => if i.val < t + 1 then x i else Classical.choice (wipe._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t + 1⟩, x⟩, inst⟩)⟩, inst⟩)) = fun i => if i.val < t then x i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t⟩, x⟩, inst⟩) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q6 := GermKit.U.standard Type
      let q17 := Draw n J
      let q35 := t + 1
      let q36 := wipe q35 x
      let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J
      let q44 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) q43 t
      let q45 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q44 q36
      have q60 := fun (q20 : ShelfModel.Stage) => have q58 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 t q21) => have q56 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20 n q23) => have q27 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q23 (@Transfer.Prog.models_empty q20) q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
        Fin (q23 i)) (@Transfer.Prog.models_empty q20) q28 :); have q54 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q20 J q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q25 q29 q26 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q53 := (fun (q32 : Reidx q20) (q33 : (i : ShelfModel.Sample) → Fin (q23 (q32.run i)) → q25 (q32.run i)) (q34 : Rep q32.stage q36 q33) =>
        have q51 := (fun (q37 : Reidx q32.stage) (q38 : ∀ (i : ShelfModel.Sample), Nonempty (q25 (q32.run (q37.run i)))) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q23 (q32.run (q37.run i)))
        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q24 q32) q37) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q25 (q32.run (q37.run i))) q39 (Rep.reidx (Rep.reidx q26 q32) q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q21 (q32.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q22 q32) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q17 _ q36 _ (fun i => q33 (q37.run i)) q41 (Rep.reidx q34 q37) :); have q46 := (@Transfer.Prog.models_assumeProof q37.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
        Nonempty ρ.1.1.2) _ q45 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q23 (q32.run (q37.run i))⟩, q25 (q32.run (q37.run i))⟩, q21 (q32.run (q37.run i))⟩, q33 (q37.run i)⟩) q38 q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HFin n) _ (fun i => Fin (q23 (q32.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q25 (q32.run
        (q37.run i))) q47 (Rep.reidx (Rep.reidx q26 q32) q37) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (@Transfer.Prog.fits q37.stage
        ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2)
        (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) q45 qi1) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q23 (q32.run (q37.run i))⟩, q25
        (q32.run (q37.run i))⟩, q21 (q32.run (q37.run i))⟩, q33 (q37.run i)⟩, q38 i⟩) q46 q49 :); (Transfer.doneBase q37.stage _ q50 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q26 q32)) q51 :) :);
        (Transfer.discharge _ _ q17 _ _ q31 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q58 :)
      let q85 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) q43 q35) x
      have q100 := fun (q64 : ShelfModel.Stage) => have q98 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q64 q35 q65) => have q96 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q64 n q67) => have q71 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q67 (@Transfer.Prog.models_empty q64) q68 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
        Fin (q67 i)) (@Transfer.Prog.models_empty q64) q72 :); have q94 := (fun (q69 : ShelfModel.Sample → Type) (q70 : Rep q64 J q69) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q69 q73 q70 :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q93 := (fun (q76 : Reidx q64) (q77 : (i : ShelfModel.Sample) → Fin (q67 (q76.run i)) → q69 (q76.run i)) (q78 : Rep q76.stage x q77) =>
        have q91 := (fun (q79 : Reidx q76.stage) (q80 : ∀ (i : ShelfModel.Sample), Nonempty (q69 (q76.run (q79.run i)))) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q67 (q76.run (q79.run i)))
        (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q68 q76) q79) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q69 (q76.run (q79.run i))) q81 (Rep.reidx (Rep.reidx q70 q76) q79) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q65 (q76.run (q79.run i))) q82 (Rep.reidx (Rep.reidx q66 q76) q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q17 _ x _ (fun i => q77 (q79.run i)) q83 (Rep.reidx q78 q79) :); have q86 := (@Transfer.Prog.models_assumeProof q79.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
        Nonempty ρ.1.1.2) _ q85 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q67 (q76.run (q79.run i))⟩, q69 (q76.run (q79.run i))⟩, q65 (q76.run (q79.run i))⟩, q77 (q79.run i)⟩) q80 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HFin n) _ (fun i => Fin (q67 (q76.run (q79.run i)))) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q69 (q76.run
        (q79.run i))) q87 (Rep.reidx (Rep.reidx q70 q76) q79) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :); have q90 := (@Transfer.Prog.fits q79.stage
        ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2)
        (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) q85 qi1) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q67 (q76.run (q79.run i))⟩, q69
        (q76.run (q79.run i))⟩, q65 (q76.run (q79.run i))⟩, q77 (q79.run i)⟩, q80 i⟩) q86 q89 :); (Transfer.doneBase q79.stage _ q90 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q70 q76)) q91 :) :);
        (Transfer.discharge _ _ q17 _ _ q75 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 1) Type) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q96 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q98 :)
      have q144 := fun (q109 : ShelfModel.Stage) => have q142 := (fun (q110 : ShelfModel.Sample → ℕ) (q111 : Rep q109 t q110) => have q140 := (fun (q112 : ShelfModel.Sample → ℕ) (q113 : Rep q109 n q112) =>
        have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q112 (@Transfer.Prog.models_empty q109) q113 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q116 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q112 i)) (@Transfer.Prog.models_empty q109) q117 :); have q138 := (fun (q114 : ShelfModel.Sample → Type) (q115 : Rep q109 J q114) =>
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q114 q118 q115 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q119 :); have q137 := (fun (q121 : Reidx q109)
        (q122 : (i : ShelfModel.Sample) → Fin (q112 (q121.run i)) → q114 (q121.run i)) (q123 : Rep q121.stage x q122) => have q135 := (fun (q124 : Reidx q121.stage) (q125 : ∀ (i : ShelfModel.Sample), Nonempty (q114 (q121.run
        (q124.run i)))) => have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q112 (q121.run (q124.run i))) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx (Rep.reidx q113 q121) q124) :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q114 (q121.run (q124.run i))) q126 (Rep.reidx (Rep.reidx q115 q121) q124) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
        (fun i => q110 (q121.run (q124.run i))) q127 (Rep.reidx (Rep.reidx q111 q121) q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 _ x _ (fun i => q122 (q124.run i)) q128 (Rep.reidx q123 q124) :);
        have q130 := (@Transfer.Prog.models_assumeProof q124.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
        (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q44 x) qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q112 (q121.run (q124.run i))⟩, q114 (q121.run (q124.run i))⟩, q110 (q121.run (q124.run i))⟩, q122 (q124.run i)⟩) q125 q129 :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q112 (q121.run (q124.run i)))) (@Transfer.Prog.models_empty q124.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q126) :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q114 (q121.run (q124.run i))) q131 (Rep.reidx (Rep.reidx q115 q121) q124) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (@Transfer.Prog.fits q124.stage ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
        if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J))
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q44 x) qi1) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q112 (q121.run (q124.run i))⟩, q114 (q121.run (q124.run i))⟩, q110 (q121.run
        (q124.run i))⟩, q122 (q124.run i)⟩, q125 i⟩) q130 q133 :); (Transfer.doneBase q124.stage _ q134 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q115 q121)) q135 :) :);
        (Transfer.discharge _ _ q17 _ _ q120 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 (Type 1) Type) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 Type ℕ) q140 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 Type ℕ) q142 :)
      have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q157 := (fun
        (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q4 q11 q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q155 := (fun
        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 t q7) => have q154 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i)) → q4 (q14.run i)) (q16 : Rep q14.stage x q15) => have q152 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), Nonempty (q4 (q14.run (q18.run i)))) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q14) q18) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q14.run (q18.run i))) q61 (Rep.reidx (Rep.reidx q5 q14) q18) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ t _ (fun i => q7 (q14.run (q18.run i))) q62 (Rep.reidx (Rep.reidx q8 q14) q18) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q14) q18)) (@Transfer.tr_std _ ℕ _)) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _
        (fun i => q7 (q14.run (q18.run i)) + 1) q62 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 _ x _ (fun i => q15 (q18.run i)) q102 (Rep.reidx q16 q18) :);
        have q104 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ q85 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4
        (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i)) + 1⟩, q15 (q18.run i)⟩) q19 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ q104 :); have q106 := (@Transfer.Prog.models_push q18.stage
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q44 q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩) (fun (i : ShelfModel.Sample) => fun
        (x43 : Fin (q2 (q14.run (q18.run i)))) => @ite (q4 (q14.run (q18.run i))) (x43.val < q7 (q14.run (q18.run i)) + 1) _ (q15 (q18.run i) x43) (@Classical.choice (q4 (q14.run (q18.run i))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Type) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q4 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i))))
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q7 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q15 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))
        (q19 i)).2))) q63 q105 :); have q107 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ q45 qi1 (fun (i : ShelfModel.Sample) =>
        @Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩) (fun (x44 : Fin (q2 (q14.run (q18.run i)))) =>
        @ite (q4 (q14.run (q18.run i))) (x44.val < q7 (q14.run (q18.run i)) + 1) _ (q15 (q18.run i) x44) (@Classical.choice (q4 (q14.run (q18.run i))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q4 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (@HAdd.hAdd Nat Nat Nat
        (@instHAdd Nat instAddNat) (q7 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q15 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))
        (q19 i)).2)))) q19 q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q107 :); have q145 := (@Transfer.Prog.models_assumeProof q18.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 q44 x) qi1 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩, q15 (q18.run i)⟩) q19 (@Transfer.Prog.models_push _ _ _ q17 q44 x _ _ q63 (Rep.reidx q16 q18)) :);
        have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q144) _ q145 :); have q147 := (Transfer.tr_eq _ _ (wipe t q36) (wipe t x) _ _ q108 q146 :); have q150 := (fun (q148 : ShelfModel.Sample) => @q0 (q2 (q14.run
        (q18.run q148))) _ (q7 (q14.run (q18.run q148))) (q15 (q18.run q148)) (q19 q148) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q147 q150) :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _
        (Rep.reidx q5 q14)) q152 :) :); (Transfer.discharge _ _ q17 _ _ q13 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q159 :)
      exact Transfer.doneClose _ _ q161); rename_i qc0; clear n J qc0 wipe_step t x; intro n J t x _); funext; simp; grind

@[simp] theorem peek_step (t) (x : Draw n J) : peek t (wipe (t+1) x) = peek t x := by
  (suffices q0 : ∀ {J : Type} (t : ℕ) {n : ℕ} (x : Fin n → J) [inst : Nonempty J], (if h : t < n then (fun i => if i.val < t + 1 then x i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t + 1⟩, x⟩, inst⟩))
     ⟨t, h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, J⟩, t⟩, n⟩, fun i => if i.val < t + 1 then x i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, n⟩, J⟩, t + 1⟩, x⟩, inst⟩)⟩, inst⟩)) = if h : t < n then x
     ⟨t, h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, J⟩, t⟩, n⟩, x⟩, inst⟩) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q17 := Draw n J
      let q35 := t + 1
      let q36 := wipe q35 x
      let q43 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) t) n
      let q44 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 q43 q36
      have q56 := fun (q20 : ShelfModel.Stage) => have q54 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 t q21) => have q52 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q20 n q23) => have q27 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q23 (@Transfer.Prog.models_empty q20) q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i =>
        Fin (q23 i)) (@Transfer.Prog.models_empty q20) q28 :); have q50 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q20 J q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q25 q29 q26 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q49 := (fun (q32 : Reidx q20) (q33 : (i : ShelfModel.Sample) → Fin (q23 (q32.run i)) → q25 (q32.run i)) (q34 : Rep q32.stage q36 q33) =>
        have q47 := (fun (q37 : Reidx q32.stage) (q38 : ∀ (i : ShelfModel.Sample), Nonempty (q25 (q32.run (q37.run i)))) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q25 (q32.run (q37.run i)))
        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q26 q32) q37) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q21 (q32.run (q37.run i))) q39 (Rep.reidx (Rep.reidx q22 q32) q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q23 (q32.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q24 q32) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 _ q36 _
        (fun i => q33 (q37.run i)) q41 (Rep.reidx q34 q37) :); have q45 := (@Transfer.Prog.models_assumeProof q37.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ q44 qi1
        (fun i => ⟨⟨⟨⟨PUnit.unit, q25 (q32.run (q37.run i))⟩, q21 (q32.run (q37.run i))⟩, q23 (q32.run (q37.run i))⟩, q33 (q37.run i)⟩) q38 q42 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ =>
        if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else Classical.choice ρ.2) _ J _ q45 (Rep.reidx (Rep.reidx q26 q32) q37) :); (Transfer.doneBase q37.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ qi1 _
        (Transfer.tr_nonempty _ _ (Rep.reidx q26 q32)) q47 :) :); (Transfer.discharge _ _ q17 _ _ q31 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q54 :)
      let q81 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) q35) x
      have q96 := fun (q60 : ShelfModel.Stage) => have q94 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q60 q35 q61) => have q92 := (fun (q63 : ShelfModel.Sample → ℕ) (q64 : Rep q60 n q63) => have q67 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q63 (@Transfer.Prog.models_empty q60) q64 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i =>
        Fin (q63 i)) (@Transfer.Prog.models_empty q60) q68 :); have q90 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q60 J q65) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q65 q69 q66 :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q89 := (fun (q72 : Reidx q60) (q73 : (i : ShelfModel.Sample) → Fin (q63 (q72.run i)) → q65 (q72.run i)) (q74 : Rep q72.stage x q73) =>
        have q87 := (fun (q75 : Reidx q72.stage) (q76 : ∀ (i : ShelfModel.Sample), Nonempty (q65 (q72.run (q75.run i)))) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q63 (q72.run (q75.run i)))
        (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q64 q72) q75) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q65 (q72.run (q75.run i))) q77 (Rep.reidx (Rep.reidx q66 q72) q75) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q61 (q72.run (q75.run i))) q78 (Rep.reidx (Rep.reidx q62 q72) q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q17 _ x _ (fun i => q73 (q75.run i)) q79 (Rep.reidx q74 q75) :); have q82 := (@Transfer.Prog.models_assumeProof q75.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
        Nonempty ρ.1.1.2) _ q81 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q63 (q72.run (q75.run i))⟩, q65 (q72.run (q75.run i))⟩, q61 (q72.run (q75.run i))⟩, q73 (q75.run i)⟩) q76 q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (HFin n) _ (fun i => Fin (q63 (q72.run (q75.run i)))) (@Transfer.Prog.models_empty q75.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q77) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q65 (q72.run
        (q75.run i))) q83 (Rep.reidx (Rep.reidx q66 q72) q75) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q75.stage
        ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2)
        (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) q81 qi1) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q63 (q72.run (q75.run i))⟩, q65
        (q72.run (q75.run i))⟩, q61 (q72.run (q75.run i))⟩, q73 (q75.run i)⟩, q76 i⟩) q82 q85 :); (Transfer.doneBase q75.stage _ q86 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q66 q72)) q87 :) :);
        (Transfer.discharge _ _ q17 _ _ q71 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 1) Type) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type ℕ) q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type ℕ) q94 :)
      have q139 := fun (q107 : ShelfModel.Stage) => have q137 := (fun (q108 : ShelfModel.Sample → ℕ) (q109 : Rep q107 t q108) => have q135 := (fun (q110 : ShelfModel.Sample → ℕ) (q111 : Rep q107 n q110) =>
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q110 (@Transfer.Prog.models_empty q107) q111 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q110 i)) (@Transfer.Prog.models_empty q107) q115 :); have q133 := (fun (q112 : ShelfModel.Sample → Type) (q113 : Rep q107 J q112) =>
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q112 q116 q113 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q117 :); have q132 := (fun (q119 : Reidx q107)
        (q120 : (i : ShelfModel.Sample) → Fin (q110 (q119.run i)) → q112 (q119.run i)) (q121 : Rep q119.stage x q120) => have q130 := (fun (q122 : Reidx q119.stage) (q123 : ∀ (i : ShelfModel.Sample), Nonempty (q112 (q119.run
        (q122.run i)))) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q112 (q119.run (q122.run i))) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q113 q119) q122) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q108 (q119.run (q122.run i))) q124 (Rep.reidx (Rep.reidx q109 q119) q122) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q110 (q119.run (q122.run i))) q125 (Rep.reidx (Rep.reidx q111 q119) q122) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 _ x _ (fun i => q120 (q122.run i)) q126 (Rep.reidx q121 q122) :);
        have q128 := (@Transfer.Prog.models_assumeProof q122.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)
        (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 q43 x) qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q112 (q119.run (q122.run i))⟩, q108 (q119.run (q122.run i))⟩, q110 (q119.run (q122.run i))⟩, q120 (q122.run i)⟩) q123 q127 :); have q129 := (Transfer.Prog.fits _
        (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else Classical.choice ρ.2) _ J _ q128 (Rep.reidx (Rep.reidx q113 q119) q122) :); (Transfer.doneBase q122.stage _ q129 :) :);
        (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q113 q119)) q130 :) :); (Transfer.discharge _ _ q17 _ _ q118 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 (Type 1) Type) q133 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 Type ℕ) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 Type ℕ) q137 :)
      have q156 := fun (q1 : ShelfModel.Stage) => have q154 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q152 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 t q5) => have q150 := (fun (q7 : ShelfModel.Sample → ℕ)
        (q8 : Rep q1 n q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q2 q11 q3 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q149 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q7 (q14.run i)) → q2 (q14.run i)) (q16 : Rep q14.stage x q15) => have q147 := (fun
        (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q14.run (q18.run i)))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q14.run (q18.run i)))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q14) q18) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q5 (q14.run (q18.run i))) q57 (Rep.reidx (Rep.reidx q6 q14) q18) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q14.run (q18.run i))) q58 (Rep.reidx (Rep.reidx q8 q14) q18) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat t 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q6 q14) q18))
        (@Transfer.tr_std _ ℕ _)) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q14.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q14) q18) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q14.run (q18.run i))) q98 (Rep.reidx (Rep.reidx q3 q14) q18) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q5
        (q14.run (q18.run i)) + 1) q99 q97 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q17 _ x _ (fun i => q15 (q18.run i)) q100 (Rep.reidx q16 q18) :);
        have q102 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ q81 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q7 (q14.run (q18.run i))⟩, q2
        (q14.run (q18.run i))⟩, q5 (q14.run (q18.run i)) + 1⟩, q15 (q18.run i)⟩) q19 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q102 :); have q104 := (@Transfer.Prog.models_push q18.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 q43 q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q5 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩) (fun (i : ShelfModel.Sample) => fun
        (x44 : Fin (q7 (q14.run (q18.run i)))) => @ite (q2 (q14.run (q18.run i))) (x44.val < q5 (q14.run (q18.run i)) + 1) _ (q15 (q18.run i) x44) (@Classical.choice (q2 (q14.run (q18.run i))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Type) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q7 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q2 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i))))
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q5 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q15 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))
        (q19 i)).2))) q59 q103 :); have q105 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ q44 qi1 (fun (i : ShelfModel.Sample) =>
        @Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q5 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩) (fun (x45 : Fin (q7 (q14.run (q18.run i)))) => @ite
        (q2 (q14.run (q18.run i))) (x45.val < q5 (q14.run (q18.run i)) + 1) _ (q15 (q18.run i) x45) (@Classical.choice (q2 (q14.run (q18.run i))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) => Nonempty ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Type) => Nat) => Fin ρ.1.1.2 → ρ.1.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Type)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q7 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (q2 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))) (@HAdd.hAdd Nat Nat Nat
        (@instHAdd Nat instAddNat) (q5 (@Reidx.run q1 q14 (@Reidx.run (@Reidx.stage q1 q14) q18 i))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q15 (@Reidx.run (@Reidx.stage q1 q14) q18 i)))
        (q19 i)).2)))) q19 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q105 :); have q140 := (@Transfer.Prog.models_assumeProof q18.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 q43 x) qi1 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q5 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩, q15 (q18.run i)⟩) q19 (@Transfer.Prog.models_push _ _ _ q17 q43 x _ _ q59 (Rep.reidx q16 q18)) :);
        have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q140 :); have q142 := (Transfer.tr_eq _ _ (peek t q36) (peek t x) _ _ q106 q141 :); have q145 := (fun (q143 : ShelfModel.Sample) => @q0 _ (q5 (q14.run
        (q18.run q143))) (q7 (q14.run (q18.run q143))) (q15 (q18.run q143)) (q19 q143) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q142 q145) :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _
        (Rep.reidx q3 q14)) q147 :) :); (Transfer.discharge _ _ q17 _ _ q13 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q152 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q154 :)
      exact Transfer.doneClose _ _ q156); rename_i qc0; clear n J qc0 peek_step t x; intro J t n x _); split <;> simp

theorem refresh [Testable J] [Testable (Draw n J)] {t} (l : t < n)
    (f : Draw n J → J → G.R) (h : ∀ x j, f (wipe t x) j = f x j)
    (lf : Legal f) :
    ravg (fun x => f x (peek t x)) = ravg (fun x => ravg (f x)) := by
  obtain ⟨i,e⟩ : ∃ i : HFin n, hval i = t := by (suffices q0 : ∀ {t n : ℕ}, t < n → ∃ (i : Fin n), i.val = t from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                      (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                      (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
                                                      have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q21 := (fun (q13 : NSA.Obj.El (HFin n)) (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Fin (q4
                                                      (q9.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run i)))
                                                      (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q13 _ q15 q17 q16 :);
                                                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q13) _ q18 :); (Transfer.tr_eq _ _ (hval q13) _ _ _ q19 (Rep.reidx (Rep.reidx q3 q9) q14) :) :);
                                                      have q22 := (Transfer.tr_ex (HFin n) _ (fun i => hval i = t) (fun i i_1 => i_1.val = q2 (q9.run i)) q12 q21 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0
                                                      (q10 q23)) :); (Transfer.doneBase q9.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                                    exact Transfer.doneClose _ _ q30); rename_i qc0; clear n refresh qc0 t l f h lf; intro t n l); exact ⟨⟨t,l⟩,rfl⟩
  subst t
  rw [ravg_put (lf := by exact fun (I : Probe) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J_1 → NSA.Obj.El (Draw n J)) (a : Plot x) => Plot.app (Plot.app (lf J_1) ‹Plot x›)
                           (Transfer.Prog.plot_read { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 } (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 }) => ρ.1.1.1.1.2) (fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 }) => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else Classical.choice ((fun
    (ρ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2) // Nonempty ρ.1.1.1.2 }) => ρ.2) ρ)) (Transfer.Prog.plot_assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun
    (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) => Nonempty ρ.1.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) =>
    Fin ρ.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ℕ)
    (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (hval i)) n) J_1) ‹Plot x›)))) i _]
  congr 1; funext x; congr 1; funext j
  rw [← h]
  have a : peek (hval i) (put x i j) = j := by (suffices q0 : ∀ {x17 : Type}, ∀ {x18 : ℕ}, ∀ (x19 : Fin x18), ∀ (x20 : Fin x18 → x17), ∀ (x21 : x17), ∀ [x22 : Nonempty x17], @Eq x17 (@dite x17 (x19.val < x18) _ (fun (x23 : x19.val < x18) =>
                                                  @Function.update (Fin x18) (fun a => x17) (fun a b => Classical.propDecidable (a = b)) x20 x19 x21 (⟨x19.val, x23⟩)) (fun (x23 : ¬x19.val < x18) => @Classical.choice x17 (@peek._proof_1
                                                  (@Subtype.mk ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
                                                  Fin ρ.2 → ρ.1.1.2) (⟨⟨⟨PUnit.unit, x17⟩, x19.val⟩, x18⟩) (@Function.update (Fin x18) (fun a => x17) (fun a b => Classical.propDecidable (a = b)) x20 x19 x21)) x22)))) x21 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ _
                                                   let q46 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ)
                                                     (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (hval i)) n)
                                                     (put x i j)
                                                   have q58 := fun (q25 : ShelfModel.Stage) => have q56 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q25 (hval i) q26) => have q54 := (fun (q28 : ShelfModel.Sample → ℕ)
                                                     (q29 : Rep q25 n q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q28 (@Transfer.Prog.models_empty q25) q29 :); have q33 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q28 i))
                                                     (@Transfer.Prog.models_empty q25) q33 :); have q52 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q25 J q30) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ J _ q30 q34 q31 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q51 := (fun (q37 : Reidx q25)
                                                     (q38 : (i : ShelfModel.Sample) → Fin (q28 (q37.run i)) → q30 (q37.run i)) (q39 : Rep q37.stage (put x i j) q38) => have q49 := (fun (q40 : Reidx q37.stage)
                                                     (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q30 (q37.run (q40.run i)))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q30 (q37.run
                                                     (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q31 q37) q40) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => q26
                                                     (q37.run (q40.run i))) q42 (Rep.reidx (Rep.reidx q27 q37) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q28 (q37.run (q40.run i))) q43
                                                     (Rep.reidx (Rep.reidx q29 q37) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n J) _ (put x i j) _ (fun i => q38 (q40.run i)) q44
                                                     (Rep.reidx q39 q40) :); have q47 := (@Transfer.Prog.models_assumeProof q40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ =>
                                                     Nonempty ρ.1.1.1.2) _ q46 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q30 (q37.run (q40.run i))⟩, q26 (q37.run (q40.run i))⟩, q28 (q37.run (q40.run i))⟩, q38 (q40.run i)⟩) q41 q45 :);
                                                     have q48 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else Classical.choice ρ.2) _ J _ q47 (Rep.reidx
                                                     (Rep.reidx q31 q37) q40) :); (Transfer.doneBase q40.stage _ q48 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q31 q37)) q49 :) :);
                                                     (Transfer.discharge _ _ (Draw n J) _ _ q36 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 1) Type) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q25 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q56 :)
                                                   have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q87 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                                     have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :);
                                                     have q86 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
                                                     (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :);
                                                     have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q12 :);
                                                     have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q8.run i)) q13 (Rep.reidx q3 q8) :); have q15 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q84 := (fun (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Fin (q4 (q8.run (q16.run i))) → q2 (q8.run (q16.run i)))
                                                     (q18 : Rep q16.stage x q17) => have q82 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q19.run i)))) (q21 : Rep q19.stage j q20) =>
                                                     have q22 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q19) :); have q81 := (fun (q23 : Reidx q19.stage) (q24 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q8.run
                                                     (q16.run (q19.run (q23.run i)))))) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q8) q16) q19) q23 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ n _ (fun i => q4 (q8.run (q16.run (q19.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                     (HFin n) _ i _ (fun i => q9 (q16.run (q19.run (q23.run i)))) q60 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q9 q10 q16) q19) q23) :);
                                                     have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q61 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q19) q23 :);
                                                     have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q8.run (q16.run (q19.run (q23.run i)))))
                                                     (@Transfer.Prog.models_empty q23.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 (q16.run (q19.run
                                                     (q23.run i)))).val) q64 q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run (q16.run (q19.run (q23.run i))))) q65 q59 :);
                                                     have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q8.run (q16.run (q19.run (q23.run i))))))
                                                     (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q60) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i =>
                                                     q2 (q8.run (q16.run (q19.run (q23.run i))))) q67 q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin n) J) _ x _ (fun i => q17 (q19.run (q23.run i))) q68
                                                     (Rep.reidx (@Rep.reidx _ _ _ x q17 q18 q19) q23) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ i _ (fun i => q9 (q16.run (q19.run (q23.run i)))) q69
                                                     (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q9 q10 q16) q19) q23) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q20
                                                     (q23.run i)) q70 (Rep.reidx q21 q23) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@put._proof_1 (HFin n) J x i j) _ q71 :); have q73 := (@Transfer.Prog.models_push q23.stage
                                                     ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                     ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (hval i)) n) (put x i j) (fun i =>
                                                     ⟨⟨⟨PUnit.unit, q2 (q8.run (q16.run (q19.run (q23.run i))))⟩, (q9 (q16.run (q19.run (q23.run i)))).val⟩, q4 (q8.run (q16.run (q19.run (q23.run i))))⟩) (fun (x58 : ShelfModel.Sample) =>
                                                     @Function.update (Fin (q4 (q8.run (q16.run (q19.run (q23.run x58)))))) (fun a => q2 (q8.run (q16.run (q19.run (q23.run x58))))) (fun a b => Classical.propDecidable (a = b)) (q17 (q19.run
                                                     (q23.run x58))) (q9 (q16.run (q19.run (q23.run x58)))) (q20 (q23.run x58))) q66 q72 :); have q74 := (@Transfer.Prog.models_assumeProof q23.stage
                                                     ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ q46 qi1 (fun (x59 : ShelfModel.Sample) => @Sigma.mk
                                                     ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (⟨⟨⟨PUnit.unit, q2 (q8.run (q16.run (q19.run (q23.run x59))))⟩, (q9 (q16.run (q19.run (q23.run x59)))).val⟩, q4
                                                     (q8.run (q16.run (q19.run (q23.run x59))))⟩) (@Function.update (Fin (q4 (q8.run (q16.run (q19.run (q23.run x59)))))) (fun a => q2 (q8.run (q16.run (q19.run (q23.run x59))))) (fun a b =>
                                                     Classical.propDecidable (a = b)) (q17 (q19.run (q23.run x59))) (q9 (q16.run (q19.run (q23.run x59)))) (q20 (q23.run x59)))) q24 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q58) _ q74 :); have q76 := (Transfer.tr_eq _ _ (peek (hval i) (put x i j)) _ _ _ q75 (Rep.reidx q21 q23) :); have q79 := (fun (q77 : ShelfModel.Sample) => @q0 _
                                                     (q4 (q8.run (q16.run (q19.run (q23.run q77))))) (q9 (q16.run (q19.run (q23.run q77)))) (q17 (q19.run (q23.run q77))) (q20 (q23.run q77)) (q24 q77) :); (Transfer.doneBase q23.stage _
                                                     (Transfer.finish _ _ q76 q79) :) :); (Transfer.dischargeProof _ _ _ qi1 _ q22 q81 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q16) q82 :) :); (Transfer.discharge _ _
                                                     (Arr (HFin n) J) _ _ q15 q84 :) :); (Transfer.discharge _ _ (HFin n) _ _ q7 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
                                                   exact Transfer.doneClose _ _ q91); rename_i qc2 qc1 qc0; clear n J qc2 refresh qc1 qc0 f lf i l h x j; intro J n i x j _); simp
  have b : wipe (hval i) (put x i j) = wipe (hval i) x := by
    (suffices q0 : ∀ {x18 : ℕ}, ∀ {x19 : Type}, ∀ (x20 : Fin x18), ∀ (x21 : Fin x18 → x19), ∀ (x22 : x19), ∀ [x23 : Nonempty x19], @Eq (Fin x18 → x19) (fun (x24 : Fin x18) => @ite x19 (x24.val < x20.val) _ (@Function.update (Fin x18)
       (fun a => x19) (fun a b => Classical.propDecidable (a = b)) x21 x20 x22 x24) (@Classical.choice x19 (@wipe._proof_1 (@Subtype.mk ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2)
       (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (⟨⟨⟨PUnit.unit, x18⟩, x19⟩, x20.val⟩) (@Function.update (Fin x18) (fun a => x19) (fun a b => Classical.propDecidable
       (a = b)) x21 x20 x22)) x23)))) (fun i => if i.val < x20.val then x21 i else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x18⟩, x19⟩, x20.val⟩, x21⟩, x23⟩)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _
        let q6 := GermKit.U.standard Type
        let q41 := Draw n J
        let q48 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J)
          (hval i)
        let q49 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q41 q48 (put x i j)
        have q64 := fun (q26 : ShelfModel.Stage) => have q62 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 (hval i) q27) => have q60 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26 n q29) =>
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q29 (@Transfer.Prog.models_empty q26) q30 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q29 i)) (@Transfer.Prog.models_empty q26) q34 :); have q58 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q26 J q31) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ J _ q31 q35 q32 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q57 := (fun (q38 : Reidx q26) (q39 : (i : ShelfModel.Sample) → Fin (q29 (q38.run i)) → q31 (q38.run i))
          (q40 : Rep q38.stage (put x i j) q39) => have q55 := (fun (q42 : Reidx q38.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty (q31 (q38.run (q42.run i)))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
          (fun i => q29 (q38.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q30 q38) q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q31 (q38.run (q42.run i))) q44
          (Rep.reidx (Rep.reidx q32 q38) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => q27 (q38.run (q42.run i))) q45 (Rep.reidx (Rep.reidx q28 q38) q42) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q41 _ (put x i j) _ (fun i => q39 (q42.run i)) q46 (Rep.reidx q40 q42) :); have q50 := (@Transfer.Prog.models_assumeProof q42.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ q49 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q38.run (q42.run i))⟩, q31 (q38.run (q42.run i))⟩, q27 (q38.run (q42.run i))⟩, q39
          (q42.run i)⟩) q43 q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q29 (q38.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q31 (q38.run (q42.run i))) q51 (Rep.reidx (Rep.reidx q32 q38) q42) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :);
          have q54 := (@Transfer.Prog.fits q42.stage ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
          if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) q49 qi1) q41
          (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q29 (q38.run (q42.run i))⟩, q31 (q38.run (q42.run i))⟩, q27 (q38.run (q42.run i))⟩, q39 (q42.run i)⟩, q43 i⟩) q50 q53 :); (Transfer.doneBase q42.stage _ q54 :) :); (Transfer.dischargeProof _ _ _ qi1 _
          (Transfer.tr_nonempty _ _ (Rep.reidx q32 q38)) q55 :) :); (Transfer.discharge _ _ q41 _ _ q37 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q26 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q62 :)
        let q102 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q41 q48 x
        have q117 := fun (q81 : ShelfModel.Stage) => have q115 := (fun (q82 : ShelfModel.Sample → ℕ) (q83 : Rep q81 (hval i) q82) => have q113 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81 n q84) =>
          have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q84 (@Transfer.Prog.models_empty q81) q85 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q84 i)) (@Transfer.Prog.models_empty q81) q89 :); have q111 := (fun (q86 : ShelfModel.Sample → Type) (q87 : Rep q81 J q86) => have q91 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ J _ q86 q90 q87 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q110 := (fun (q93 : Reidx q81) (q94 : (i : ShelfModel.Sample) → Fin (q84 (q93.run i)) → q86 (q93.run i))
          (q95 : Rep q93.stage x q94) => have q108 := (fun (q96 : Reidx q93.stage) (q97 : ∀ (i : ShelfModel.Sample), Nonempty (q86 (q93.run (q96.run i)))) => have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
          q84 (q93.run (q96.run i))) (@Transfer.Prog.models_empty q96.stage) (Rep.reidx (Rep.reidx q85 q93) q96) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q86 (q93.run (q96.run i))) q98 (Rep.reidx
          (Rep.reidx q87 q93) q96) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => q82 (q93.run (q96.run i))) q99 (Rep.reidx (Rep.reidx q83 q93) q96) :); have q101 := (Transfer.Prog.models_push _
          (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q41 _ x _ (fun i => q94 (q96.run i)) q100 (Rep.reidx q95 q96) :); have q103 := (@Transfer.Prog.models_assumeProof q96.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2))
          (fun ρ => Nonempty ρ.1.1.2) _ q102 qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q84 (q93.run (q96.run i))⟩, q86 (q93.run (q96.run i))⟩, q82 (q93.run (q96.run i))⟩, q94 (q96.run i)⟩) q97 q101 :); have q104 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q84 (q93.run (q96.run i)))) (@Transfer.Prog.models_empty q96.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _
          (fun i => q86 (q93.run (q96.run i))) q104 (Rep.reidx (Rep.reidx q87 q93) q96) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (@Transfer.Prog.fits q96.stage
          ({ ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else Classical.choice ρ.2)
          (Transfer.Prog.assumeProof ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) (Nonempty (NSA.Obj.El J)) q102 qi1) q41 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q84 (q93.run (q96.run i))⟩, q86
          (q93.run (q96.run i))⟩, q82 (q93.run (q96.run i))⟩, q94 (q96.run i)⟩, q97 i⟩) q103 q106 :); (Transfer.doneBase q96.stage _ q107 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ (Rep.reidx q87 q93)) q108 :) :);
          (Transfer.discharge _ _ q41 _ _ q92 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type 1) Type) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q113 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q115 :)
        have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q130 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q129 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q9.run i)))
          (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q127 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Fin
          (q2 (q9.run (q17.run i))) → q4 (q9.run (q17.run i))) (q19 : Rep q17.stage x q18) => have q125 := (fun (q20 : Reidx q17.stage) (q21 : (i : ShelfModel.Sample) → q4 (q9.run (q17.run (q20.run i)))) (q22 : Rep q20.stage j q21) =>
          have q23 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q17) q20) :); have q124 := (fun (q24 : Reidx q20.stage) (q25 : ∀ (i : ShelfModel.Sample), Nonempty (q4 (q9.run (q17.run (q20.run (q24.run i)))))) =>
          have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q17) q20) q24 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q17.run (q20.run (q24.run i)))))
          (@Transfer.Prog.models_empty q24.stage) q65 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q17) q20) q24 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run (q17.run
          (q20.run (q24.run i))))) q66 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ (fun i => q10 (q17.run (q20.run (q24.run i)))) q66 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
          (@Rep.reidx _ _ _ i q10 q11 q17) q20) q24) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q10 (q17.run
          (q20.run (q24.run i)))).val) q68 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q9.run (q17.run (q20.run (q24.run i)))))) (@Transfer.Prog.models_empty q24.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run (q17.run (q20.run (q24.run i))))) q72 q67 :); have q74 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin n) J) _ x _ (fun i => q18 (q20.run (q24.run i))) q73 (Rep.reidx (@Rep.reidx _ _ _ x q18 q19 q20) q24) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ i _ (fun i => q10
          (q17.run (q20.run (q24.run i)))) q74 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q10 q11 q17) q20) q24) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ (fun i => q21 (q24.run i)) q75
          (Rep.reidx q22 q24) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@put._proof_1 (HFin n) J x i j) _ q76 :); have q78 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ =>
          Fin ρ.1.1.2 → ρ.1.2) q41 q48 (put x i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q17.run (q20.run (q24.run i))))⟩, q4 (q9.run (q17.run (q20.run (q24.run i))))⟩, (q10 (q17.run (q20.run (q24.run i)))).val⟩) (fun
          (x61 : ShelfModel.Sample) => @Function.update (Fin (q2 (q9.run (q17.run (q20.run (q24.run x61)))))) (fun a => q4 (q9.run (q17.run (q20.run (q24.run x61))))) (fun a b => Classical.propDecidable (a = b)) (q18 (q20.run
          (q24.run x61))) (q10 (q17.run (q20.run (q24.run x61)))) (q21 (q24.run x61))) q71 q77 :); have q79 := (@Transfer.Prog.models_assumeProof q24.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ =>
          Nonempty ρ.1.1.2) _ q49 qi1 (fun (x62 : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (⟨⟨⟨PUnit.unit, q2 (q9.run (q17.run (q20.run (q24.run x62))))⟩, q4 (q9.run
          (q17.run (q20.run (q24.run x62))))⟩, (q10 (q17.run (q20.run (q24.run x62)))).val⟩) (@Function.update (Fin (q2 (q9.run (q17.run (q20.run (q24.run x62)))))) (fun a => q4 (q9.run (q17.run (q20.run (q24.run x62))))) (fun a b =>
          Classical.propDecidable (a = b)) (q18 (q20.run (q24.run x62))) (q10 (q17.run (q20.run (q24.run x62)))) (q21 (q24.run x62)))) q25 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q79 :);
          have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _ (@Transfer.Prog.models_assumeProof _ _ _ _ q102 qi1 _ q25 (@Transfer.Prog.models_push _ _ _ q41 q48 x _ _ q71 (Rep.reidx
          (@Rep.reidx _ _ _ x q18 q19 q20) q24))) :); have q119 := (Transfer.tr_eq _ _ (wipe (hval i) (put x i j)) (wipe (hval i) x) _ _ q80 q118 :); have q122 := (fun (q120 : ShelfModel.Sample) => @q0 (q2 (q9.run (q17.run (q20.run
          (q24.run q120))))) _ (q10 (q17.run (q20.run (q24.run q120)))) (q18 (q20.run (q24.run q120))) (q21 (q24.run q120)) (q25 q120) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q119 q122) :) :);
          (Transfer.dischargeProof _ _ _ qi1 _ q23 q124 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q17) q125 :) :); (Transfer.discharge _ _ (Arr (HFin n) J) _ _ q16 q127 :) :); (Transfer.discharge _ _
          (HFin n) _ _ q8 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :)
        exact Transfer.doneClose _ _ q134); rename_i qc2 qc1 qc0; clear n J qc2 refresh qc1 qc0 f lf i l h x j a; intro n J i x j _); funext u; by_cases e : u = i <;> simp [e]
  rw [a,b,h]
