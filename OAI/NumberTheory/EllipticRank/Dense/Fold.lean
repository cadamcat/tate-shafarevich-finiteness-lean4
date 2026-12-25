-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Shrink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense.Runner
open Growth
variable {k d m n l : ℕˢ} {R : Runner X Y}

def points (m : ℕˢ) (hm : G.Mod m) (hn : G.Mod n) (i : HFin n) : G.Integer :=
  num (m + hval i) (by push_cast; exact hm.add (mod_val i hn))

lemma legal_points : Legal (@points G) := by unfold points; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℕ)) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                               (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (fixed ℕ)) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : ∀ (j : NSA.Obj.El ↑J_2), Scale.Mod G ↑(x_1
                                               (ieval r_1 j))) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Scale.Mod G ↑(x (ieval r (ieval r_1 (ieval r_2 j)))))
                                               (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → NSA.Obj.El (HFin (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))))
                                               (a : Plot x_4) => Plot.app (Plot.app (legal_num J_4) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun
                                               (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun
                                               (ρ : PUnit.{1}) => ℕ) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                               (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) => ℕ) (fun
                                               (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun
                                               (ρ : PUnit.{1}) => ℕ) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                               (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) ‹Plot x_4›))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
  (fun {G : Scale} {n : NSA.Obj.El (fixed ℕ)} (m : NSA.Obj.El (fixed ℕ)) (hm : Scale.Mod G ↑m) (hn : Scale.Mod G ↑n) (i : NSA.Obj.El (HFin n)) => Eq.mpr (id (congrArg (Scale.Mod G) (hnatCast_add m (hval i)))) (Scale.Mod.add hm
  (mod_val i hn))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i)) (x_4 i))

lemma pts_inj (hm : G.Mod m) (hn : G.Mod n) :
    Function.Injective (points m hm hn) := by
  intro i j h
  have he : m + hval i = m + hval j := hnatCast_inj.mp (congrArg Subtype.val h)
  (suffices q0 : ∀ {m n : ℕ} ⦃i j : Fin n⦄, m + i.val = m + j.val → i = j from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q33 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)))
        (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q12 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q11 :); have q32 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Fin (q4 (q8.run (q13.run i)))) (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ (fun i => q2 (q8.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q5 q8) q13)) (@Rep.reidx _ _ _ i q9 q10 q13)) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 (q13.run i)).val) q16 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m (hval i)) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q8) q13) :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Fin ρ.2) (HFin n) _ j _ q14 q20 q15 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i =>
        (q14 i).val) q16 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m (hval j)) _ q23 :); have q30 := (fun (q25 : Reidx q13.stage) (q26 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q13.run
        (q25.run i))) + (q9 (q13.run (q25.run i))).val = q2 (q8.run (q13.run (q25.run i))) + (q14 (q25.run i)).val) => have q28 := (fun (q27 : ShelfModel.Sample) => @q0 _ _ _ _ (q26 q27) :); have q29 := (Transfer.finish _ _
        (@Transfer.tr_eq _ _ _ i j _ _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q9 q10 q13) q25) (@Rep.reidx _ _ _ j q14 q15 q25)) q28 :); (Transfer.doneBase q25.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ he _
        (Transfer.tr_eq _ _ _ _ _ _ q19 q24) q30 :) :); (Transfer.discharge _ _ (HFin n) _ _ q12 q32 :) :); (Transfer.discharge _ _ (HFin n) _ _ q7 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
      exact Transfer.doneClose _ _ q38); clear m n pts_inj hm hn i j h he; intro m n i j he)
  exact Fin.ext (add_left_cancel he)

lemma val_trop (i : HFin n) : (hval i : ℝˢ) < n :=
  hnatCast_lt.mpr (val_lt i)

lemma sub (h : R.Rules k) (hd : d ≤ k) (a b) :
    R.read d (a - b) = R.read d a - R.read d b := by
  apply eq_sub_of_add_eq
  rw [← h.add hd,sub_add_cancel]

/-- Constant term for row pencil. -/
def endRow (m : ℕˢ) (A : Hy Sheet) : Hy Sheet :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Sheet) × ℕ) (fun ρ => ℕ → ℕ → Letter) (fun ρ i j => (delta% (delta% ρ.1).2) (delta% ρ.2) j - Nat.cast (R := ℤ) (0 + i) • (delta% (delta% ρ.1).2) i j) (Transfer.Prog.push ((_ : PUnit.{1}) × Sheet)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Sheet) (fixed Sheet) Transfer.Prog.empty A) m) (fixed Sheet) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q7 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q6 := (Transfer.Prog.fits _ (fun ρ =>
         ℕ → ℕ → Letter) (fun (ρ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) (i j : ℕ) => ρ.1.2 ρ.2 j - HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast (OfNat.ofNat (nat_lit 0) + i)) (ρ.1.2 i j)) _ (fixed Sheet) _
         (@Transfer.Prog.models_push q1 _ _ _ _ m _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3) q5) (@Transfer.tr_std q1 Type Sheet) :); (Transfer.doneBase q1 _ q6 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q9 :)
       exact Transfer.doneClose _ _ q11))

/-- Constant term for column pencil. -/
def endCol (m n : ℕˢ) (B : Hy Sheet) : Hy Sheet :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (fun ρ => ℕ → ℕ → Letter) (fun ρ i j => (delta% (delta% (delta% ρ.1).1).2) i (delta% (delta% ρ.1).2) - Nat.cast (R := ℤ)
    ((delta% ρ.2) + j) • (delta% (delta% (delta% ρ.1).1).2) i j) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Sheet) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Sheet) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Sheet) (fixed Sheet) Transfer.Prog.empty B) n) m) (fixed Sheet) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 B q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ B _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q8 q5 :); have q12 := (fun
         (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 m q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → Letter) (fun
         (ρ : (_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (i j : ℕ) => ρ.1.1.2 i ρ.1.2 - HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast (ρ.2 + j)) (ρ.1.1.2 i j)) _ (fixed Sheet) _ q10 (@Transfer.tr_std q1 Type Sheet) :);
         (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q16 :)
       exact Transfer.doneClose _ _ q18))

private lemma finStep (m : ℕˢ) :
    ∃ (τ : HFin m ⟶ᵢ HFin (m+1)) (a : HFin (m+1)),
      (∀ j, j = a ∨ ∃ i, j = τ i) ∧ (∀ i, hval (τ i) = hval i) ∧ hval a = m := by
  (suffices q0 : ∀ (m : ℕ), ∃ (τ : Fin m → Fin (m + OfNat.ofNat (nat_lit 1))) (a : Fin (m + OfNat.ofNat (nat_lit 1))), (∀ (j : Fin (m + OfNat.ofNat
     (nat_lit 1))), j = a ∨ ∃ (i : Fin m), j = τ i) ∧ (∀ (i : Fin m), (τ i).val = i.val) ∧ a.val = m from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := m + 1
      let q12 := HFin q9
      let q16 := Arr (HFin m) q12
      have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ q7 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Fin (q2 i + 1)) q6 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q81 := (fun
        (q15 : NSA.Obj.El q16) (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Fin (q2 (q17.run i)) → Fin (q2 (q17.run i) + 1)) (q19 : Rep q17.stage q15 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
        (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q17.stage ℕ 1) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q17.run i) + 1)
        (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q79 := (fun (q25 : NSA.Obj.El q12) (q26 : Reidx q17.stage) (q27 : (i : ShelfModel.Sample) → Fin (q2
        (q17.run (q26.run i)) + 1)) (q28 : Rep q26.stage q25 q27) => have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx q3 q17) q26)) (@Transfer.tr_std _ ℕ _)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2
        (q17.run (q26.run i)) + 1) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q54 := (fun (q32 : NSA.Obj.El q12) (q33 : Reidx q26.stage)
        (q34 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q26.run (q33.run i))) + 1)) (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q17.run (q26.run (q33.run i))))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q26) q33) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q51 := (fun (q38 : NSA.Obj.El (HFin m))
        (q39 : Reidx q33.stage) (q40 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q26.run (q33.run (q39.run i)))))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (HFin m) _ (fun i => Fin (q2 (q17.run (q26.run (q33.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _
        (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q26) q33) q39))) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q26) q33) q39))
        (@Transfer.tr_std _ ℕ _)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q17.run (q26.run (q33.run (q39.run i)))) + 1) (@Transfer.Prog.models_empty q39.stage) q43 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Fin (q2 (q17.run (q26.run (q33.run
        (q39.run i)))) + 1)) q42 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ q15 _ (fun i => q18 (q26.run (q33.run (q39.run i)))) q46 (@Rep.reidx _ q16 _ q15 _ (@Rep.reidx _ q16 _ q15 _
        (@Rep.reidx _ q16 _ q15 q18 q19 q26) q33) q39) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin m) _ q38 _ q40 q47 q41 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
        (HFin m) q12 q15 q38) _ q48 :); (Transfer.tr_eq _ _ _ (ieval q15 q38) _ _ (@Rep.reidx _ q12 _ q32 q34 q35 q39) q49 :) :); have q52 := (Transfer.tr_ex (HFin m) _ (fun i => q32 = ieval q15 i) (fun i i_1 => q34 i = q18 (q26.run
        (q33.run i)) i_1) q37 q51 :); (Transfer.tr_or _ _ _ _ (@Transfer.tr_eq _ q12 _ q32 q25 q34 _ q35 (@Rep.reidx _ q12 _ q25 q27 q28 q33)) q52 :) :); have q55 := (Transfer.tr_all q12 _ (fun j => j = q25 ∨ ∃ i, j = ieval q15 i)
        (fun i j => j = q27 i ∨ ∃ i_1, j = q18 (q26.run i) i_1) q31 q54 :); have q73 := (fun (q56 : NSA.Obj.El (HFin m)) (q57 : Reidx q26.stage) (q58 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q26.run (q57.run i)))))
        (q59 : Rep q57.stage q56 q58) => have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _
        (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx q3 q17) q26) q57)) (@Transfer.tr_std _ ℕ _)) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q17.run
        (q26.run (q57.run i))) + 1) (@Transfer.Prog.models_empty q57.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 (q17.run (q26.run (q57.run i)))))
        (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx
        (Rep.reidx q3 q17) q26) q57))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Fin (q2 (q17.run (q26.run (q57.run i))) + 1)) q62
        (@Transfer.Prog.rep_readType _ _ _ _ _ q61) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ q15 _ (fun i => q18 (q26.run (q57.run i))) q63 (@Rep.reidx _ q16 _ q15 _
        (@Rep.reidx _ q16 _ q15 q18 q19 q26) q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin m) _ q56 _ q58 q64 q59 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
        (HFin m) q12 q15 q56) _ q65 :); have q67 := (@Transfer.Prog.models_push q57.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (ieval q15 q56) (fun i =>
        ⟨PUnit.unit, q2 (q17.run (q26.run (q57.run i))) + 1⟩) (fun i => q18 (q26.run (q57.run i)) (q58 i)) q61 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (ieval q15 q56)) _ q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q17.run (q26.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q26) q57) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ q56 _ q58 q69 q59 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m q56) _ q70 :); (Transfer.tr_eq _ _ (hval (ieval q15 q56))
        (hval q56) _ _ q68 q71 :) :); have q74 := (@Transfer.tr_all q26.stage (HFin m) (fun i => Fin (q2 (q17.run (q26.run i)))) (fun i => hval (ieval q15 i) = hval i) (fun i i_1 => (q18 (q26.run i) i_1).val = i_1.val)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q17) q26))) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2) q12 _ q25 _ q27 q30 q28 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 q25) _ q75 :); have q77 := (Transfer.tr_eq _ _ (hval q25) _ _ _ q76 (Rep.reidx (Rep.reidx q3 q17) q26) :);
        (Transfer.tr_and _ _ _ _ q55 (Transfer.tr_and _ _ _ _ q74 q77) :) :); (Transfer.tr_ex q12 _ (fun a => (∀ (j : NSA.Obj.El q12), j = a ∨ ∃ i, j = ieval q15 i) ∧ (∀ (i : NSA.Obj.El (HFin m)), hval (ieval q15 i) = hval i) ∧ hval a = m)
        (fun i a => (∀ (j : Fin (q2 (q17.run i) + 1)), j = a ∨ ∃ i_1, j = q18 i i_1) ∧ (∀ (i_1 : Fin (q2 (q17.run i))), (q18 i i_1).val = i_1.val) ∧ a.val = q2 (q17.run i)) q24 q79 :) :); have q82 := (@Transfer.tr_ex q1 q16 (fun i => Fin
        (q2 i) → Fin (q2 i + 1)) (fun τ => ∃ a, (∀ (j : NSA.Obj.El q12), j = a ∨ ∃ i, j = ieval τ i) ∧ (∀ (i : NSA.Obj.El (HFin m)), hval (ieval τ i) = hval i) ∧ hval a = m) (fun i τ => ∃ a, (∀ (j : Fin
        (q2 i + 1)), j = a ∨ ∃ i_1, j = τ i_1) ∧ (∀ (i_1 : Fin (q2 i)), (τ i_1).val = i_1.val) ∧ a.val = q2 i) q14 q81 :); have q84 := (Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0 (q2 q83)) :);
        (Transfer.doneBase q1 _ q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :)
      exact Transfer.doneClose _ _ q87); clear m; intro m)
  refine ⟨Fin.castSucc,Fin.last _,?_,fun _ => rfl,rfl⟩
  intro j
  by_cases h : j.val = m
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨⟨j.val, by omega⟩,Fin.ext rfl⟩

lemma zeroMod (G : Scale) : G.Mod (↑(0 : ℕˢ)) := by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                exact Classical.byContradiction q6)

section
variable [G.Small (HFin m)] [G.Small (HFin n)]

lemma row_bound [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hm : G.Mod m) (hn : G.Mod n) (hm' : G.Mod (↑(m+1 : ℕˢ))) (A : Hy Sheet) :
    G.res m * R.score d (m+1) n hm' hn A ≤
    (rows (fun i =>
      R.block d m n (endRow m A) + points 0 (zeroMod G) hm i • R.block d m n A)
      (R.block d m n A)).rank := by
  have := Scale.small_hFin hm'
  obtain ⟨τ,a,cover,eqn,last⟩ := finStep m
  conv_lhs => lhs; rw [← hcard_hFin m]
  refine row_cost (lr := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_points I) (legal_auto m I)) (legal_auto 0 I)) (plot_proof fun i => zeroMod G)) (plot_proof fun i => hm)) (R.block d (m+1) n A) _ _ _
    (pts_inj ..) _ _ cover ?_ ?_
  · intro i j
    rw [block_entry,block_entry,block_entry,last,eqn,← h.scale hd,← sub h hd]
    congr 1
    unfold points num
    dsimp
    (suffices q0 : ∀ (A : Sheet) {m : ℕ} (i : Fin m) {n : ℕ} (j : Fin n), (fun (i j : ℕ) => A m j - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat (nat_lit 0) + i)) (A i j)) i.val j.val = A m j.val - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat
       (nat_lit 0) + i.val)) (A i.val j.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q28 := fun (q18 : ShelfModel.Stage) => have q26 := (fun (q19 : ShelfModel.Sample → Sheet) (q20 : Rep q18 A q19) => have q24 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q18 m q21) => have q23 := (Transfer.Prog.fits _
          (fun ρ => ℕ → ℕ → Letter) (fun (ρ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) (i j : ℕ) => ρ.1.2 ρ.2 j - HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast (OfNat.ofNat (nat_lit 0) + i)) (ρ.1.2 i j)) _ (fixed Sheet) _
          (@Transfer.Prog.models_push q18 _ _ _ _ m _ q21 (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ A _ q19 (@Transfer.Prog.models_empty q18) q20) q22) (@Transfer.tr_std q18 Type Sheet) :); (Transfer.doneBase q18 _ q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Sheet) q26 :)
        let q40 : (Hy ℤ) := hnatCast (0 + hval i)
        let q41 := letter A (hval i) (hval j)
        let q42 := scaleLetter q40 q41
        have q43 := @instSubHy._proof_1 Letter Pi.instSub (letter A m (hval j)) q42
        have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q63 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q62 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)))
          (q10 : Rep q8.stage i q9) => have q60 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q8.stage n q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q11 (@Transfer.Prog.models_empty q8.stage) q12 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q59 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Fin (q11 (q15.run i))) (q17 : Rep q15.stage j q16) =>
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ A _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q8.run (q15.run i))) q29 (Rep.reidx (Rep.reidx q5 q8) q15) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q28) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ (endRow m A) _ (fun (i : ShelfModel.Sample) (i_1 j : ℕ) => q2 (q8.run (q15.run i)) (q4 (q8.run
          (q15.run i))) j - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat (nat_lit 0) + i_1)) (q2 (q8.run (q15.run i)) i_1 j)) (@Transfer.Prog.models_empty q15.stage) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 m i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q8) q15))
          (@Rep.reidx _ _ _ i q9 q10 q15)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 (q15.run i)).val) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
          (fun i => q11 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q12 q15) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q16 q35 q17 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 n j) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q16 i).val) q34 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 (endRow m A) (hval i)
          (hval j)) _ q38 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 A m (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q30 q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Letter)
          (fixed Letter) _ (letter A m (hval j)) _ (fun i => q2 (q8.run (q15.run i)) (q4 (q8.run (q15.run i))) (q16 i).val) (@Transfer.Prog.models_empty q15.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat 0 (hval i)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std _ ℕ _)) q33) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (0 + hval i) _ (fun i => 0 + (q9 (q15.run i)).val) (@Transfer.Prog.models_empty q15.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt (0 + hval i)) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q40 _ (fun i => Nat.cast (0 + (q9 (q15.run i)).val)) (@Transfer.Prog.models_empty q15.stage) q48 :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 A (hval i) (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q29 q33) q37) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ q41 _ (fun i => q2 (q8.run (q15.run i)) (q9 (q15.run i)).val (q16 i).val) q49 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (scaleLetter._proof_1 q40 q41) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ q42 _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat (nat_lit 0) + Fin.val (n := q4
          (q8.run (q15.run i))) (q9 (q15.run i)))) (q2 (q8.run (q15.run i)) (Fin.val (n := q4 (q8.run (q15.run i))) (q9 (q15.run i))) (q16 i).val)) q45 q52 :); have q54 := (Transfer.tr_eq _ _ (letter (endRow m A) (hval i)
          (hval j)) _ _ _ q39 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q53) :); have q57 := (fun (q55 : ShelfModel.Sample) => @q0 (q2 (q8.run (q15.run q55))) (q4 (q8.run (q15.run q55))) (q9 (q15.run q55)) (q11 (q15.run q55)) (q16 q55) :);
          (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q54 q57) :) :); (Transfer.discharge _ _ (HFin n) _ _ q14 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q60 :) :); (Transfer.discharge _ _
          (HFin m) _ _ q7 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q65 :)
        exact Transfer.doneClose _ _ q67); rename_i qc2 qc1 _; clear m n qc2 qc1 row_bound hm hn hm' A this τ a cover eqn last i j; intro A m i n j)
    rfl
  · intro i j; rw [block_entry,block_entry,eqn]

lemma col_bound [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hm : G.Mod m) (hn : G.Mod n) (hn' : G.Mod (↑(n+1 : ℕˢ))) (B : Hy Sheet) :
    G.res n * R.score d m (n+1) hm hn' B ≤
    (cols (fun j =>
      R.block d m n (endCol m n B) + points m hm hn j • R.block d m n B)
      (R.block d m n B)).rank := by
  have := Scale.small_hFin hn'
  obtain ⟨τ,a,cover,eqn,last⟩ := finStep n

  conv_lhs => lhs; rw [← hcard_hFin n]
  refine col_cost (lr := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_points I) (legal_auto n I)) (legal_auto m I)) (plot_proof fun i => hm)) (plot_proof fun i => hn)) (R.block d m (n+1) B) _ _ _
    (pts_inj ..) _ _ cover ?_ ?_
  · intro j i
    rw [block_entry,block_entry,block_entry,last,eqn,← h.scale hd,← sub h hd]
    congr 1
    unfold points num
    dsimp
    (suffices q0 : ∀ (B : Sheet) {n m : ℕ} (i : Fin m) (j : Fin n), (fun (i j : ℕ) => B i n - HSMul.hSMul (α := ℤ) (Nat.cast (m + j)) (B i j)) i.val j.val = B i.val n - HSMul.hSMul (α := ℤ) (Nat.cast (m + j.val)) (B i.val j.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q35 := fun (q18 : ShelfModel.Stage) => have q33 := (fun (q19 : ShelfModel.Sample → Sheet) (q20 : Rep q18 B q19) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ B _ q19
          (@Transfer.Prog.models_empty q18) q20 :); have q31 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q18 n q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q21 q25 q22 :); have q29 := (fun
          (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q18 m q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q23 q26 q24 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → Letter) (fun
          (ρ : (_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (i j : ℕ) => ρ.1.1.2 i ρ.1.2 - HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast (ρ.2 + j)) (ρ.1.1.2 i j)) _ (fixed Sheet) _ q27 (@Transfer.tr_std q18 Type Sheet) :);
          (Transfer.doneBase q18 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Sheet) q33 :)
        let q48 : (Hy ℤ) := hnatCast (m + hval j)
        let q49 := letter B (hval i) (hval j)
        let q50 := scaleLetter q48 q49
        have q51 := @instSubHy._proof_1 Letter Pi.instSub (letter B (hval i) n) q50
        have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 B q2) => have q71 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q69 := (fun (q6 : ShelfModel.Sample → ℕ)
          (q7 : Rep q1 m q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q68 := (fun
          (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q6 (q10.run i))) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q67 := (fun (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → Fin (q4 (q10.run
          (q15.run i)))) (q17 : Rep q15.stage j q16) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ B _ (fun i => q2 (q10.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx q3 q10) q15) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q10.run (q15.run i))) q36 (Rep.reidx (Rep.reidx q5 q10) q15) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ m _ (fun i => q6 (q10.run (q15.run i))) q37 (Rep.reidx (Rep.reidx q7 q10) q15) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Sheet) (fixed Sheet) _ (endCol m n B) _ (fun (i : ShelfModel.Sample) (i_1 j : ℕ) => q2 (q10.run (q15.run i)) i_1 (q4 (q10.run (q15.run i))) - HSMul.hSMul (α := ℤ) (Nat.cast (q6 (q10.run (q15.run i)) + j)) (q2 (q10.run
          (q15.run i)) i_1 j)) (@Transfer.Prog.models_empty q15.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q7 q10) q15)) (@Rep.reidx _ _ _ i q11 q12 q15)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11
          (q15.run i)).val) q40 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q10.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q10) q15) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q16 q43 q17 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (hval j) _ (fun i => (q16 i).val) q42 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 (endCol m n B) (hval i) (hval j)) _ q46 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 B
          (hval i) n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q36 q41) (Rep.reidx (Rep.reidx q5 q10) q15)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _
          (letter B (hval i) n) _ (fun i => q2 (q10.run (q15.run i)) (q11 (q15.run i)).val (q4 (q10.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat m (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q7 q10) q15)) q45) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + hval j) _ (fun i => q6 (q10.run (q15.run i)) + (q16 i).val) (@Transfer.Prog.models_empty q15.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt (m + hval j)) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q48 _ (fun i => Nat.cast (q6 (q10.run (q15.run i)) + (q16 i).val))
          (@Transfer.Prog.models_empty q15.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 B (hval i) (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q36 q41) q45) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ q49 _ (fun i => q2 (q10.run (q15.run i)) (q11 (q15.run i)).val (q16 i).val) q57 q58 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (scaleLetter._proof_1 q48 q49) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ q50 _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ)
          (Nat.cast (q6 (q10.run (q15.run i)) + (q16 i).val)) (q2 (q10.run (q15.run i)) (Fin.val (n := q6 (q10.run (q15.run i))) (q11 (q15.run i))) (q16 i).val)) q53 q60 :); have q62 := (Transfer.tr_eq _ _ (letter (endCol m n B) (hval i)
          (hval j)) _ _ _ q47 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q61) :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q10.run (q15.run q63))) (q4 (q10.run (q15.run q63))) (q6 (q10.run (q15.run q63))) (q11 (q15.run q63))
          (q16 q63) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ (HFin n) _ _ q14 q67 :) :); (Transfer.discharge _ _ (HFin m) _ _ q9 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q73 :)
        exact Transfer.doneClose _ _ q75); rename_i qc2 qc1 _; clear m n qc2 qc1 col_bound hm hn hn' B this τ a cover eqn last j i; intro B n m i j)
    rfl
  · intro j i; rw [block_entry,block_entry,eqn]

lemma expansion (h : R.Rules k) (hd : d ≤ k)
    {t z : ℕˢ} (ht : G.Mod t) (hz : G.Mod z) (A B : Hy Sheet) :
    R.block d m n (shrinkSheet m n t (z+1) A B) =
      R.block d m n (endRow m A) + num t ht • R.block d m n (endCol m n B) +
        num z hz • (R.block d m n A + num t ht • R.block d m n B) := by
  refine Hom.entry_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (fun i j => ?_)
  simp only [Hom.entry_add,entry_smul,block_entry,← h.scale hd,← h.add hd]
  congr 1
  unfold num
  dsimp
  (suffices q0 : ∀ {m n t z : ℕ} (A B : Sheet) (i : Fin m) (j : Fin n), packBit m n t (z + OfNat.ofNat (nat_lit 1)) A B i.val j.val = (fun (i j : ℕ) => A m j - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat (nat_lit 0) + i))
     (A i j)) i.val j.val + HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast t) ((fun (i j : ℕ) => B i n - HSMul.hSMul (α := ℤ) (Nat.cast (m + j)) (B i j)) i.val j.val) + HSMul.hSMul (α := ℤ) (Nat.cast z) (A i.val j.val + HSMul.hSMul (α := ℤ)
     (Nat.cast t) (B i.val j.val)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := fixed Sheet
      let q25 := shrinkSheet m n t (z + 1) A B
      let q44 := letter (endRow m A) (hval i) (hval j)
      let q45 := letter (endCol m n B) (hval i) (hval j)
      let q46 := scaleLetter (hnatCast t) q45
      let q47 := q44 + q46
      let q48 := letter A (hval i) (hval j)
      let q49 := letter B (hval i) (hval j)
      let q50 := scaleLetter (hnatCast t) q49
      let q51 := q48 + q50
      let q52 := scaleLetter (hnatCast z) q51
      have q63 := fun (q53 : ShelfModel.Stage) => have q61 := (fun (q54 : ShelfModel.Sample → Sheet) (q55 : Rep q53 A q54) => have q59 := (fun (q56 : ShelfModel.Sample → ℕ) (q57 : Rep q53 m q56) => have q58 := (Transfer.Prog.fits _
        (fun ρ => ℕ → ℕ → Letter) (fun (ρ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) (i j : ℕ) => ρ.1.2 ρ.2 j - HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast (OfNat.ofNat (nat_lit 0) + i)) (ρ.1.2 i j)) _ q12 _
        (@Transfer.Prog.models_push q53 _ _ _ _ m _ q56 (@Transfer.Prog.models_push q53 (PUnit.{1}) _ q12 _ A _ q54 (@Transfer.Prog.models_empty q53) q55) q57) (@Transfer.tr_std q53 Type Sheet) :); (Transfer.doneBase q53 _ q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℕ) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type Sheet) q61 :)
      let q69 := fixed Letter
      have q91 := fun (q74 : ShelfModel.Stage) => have q89 := (fun (q75 : ShelfModel.Sample → Sheet) (q76 : Rep q74 B q75) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q12 _ B _ q75 (@Transfer.Prog.models_empty q74) q76 :);
        have q87 := (fun (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q74 n q77) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q77 q81 q78 :); have q85 := (fun (q79 : ShelfModel.Sample → ℕ) (q80 : Rep q74 m q79) =>
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q79 q82 q80 :); have q84 := (Transfer.Prog.fits _ (fun ρ => ℕ → ℕ → Letter) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (i j : ℕ) =>
        ρ.1.1.2 i ρ.1.2 - HSMul.hSMul (α := ℤ) (β := Letter) (Nat.cast (ρ.2 + j)) (ρ.1.1.2 i j)) _ q12 _ q83 (@Transfer.tr_std q74 Type Sheet) :); (Transfer.doneBase q74 _ q84 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q74 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℕ) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type Sheet) q89 :)
      have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q131 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q129 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 t q6) => have q127 := (fun
        (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z q8) => have q125 := (fun (q10 : ShelfModel.Sample → Sheet) (q11 : Rep q1 A q10) => have q123 := (fun (q13 : ShelfModel.Sample → Sheet) (q14 : Rep q1 B q13) => have q122 := (fun
        (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Fin (q2 (q17.run i))) (q19 : Rep q17.stage i q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q17.run i))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q5 q17) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q121 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → Fin (q4 (q17.run
        (q22.run i)))) (q24 : Rep q22.stage j q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q17) q22) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q17.run (q22.run i))) q26 (Rep.reidx (Rep.reidx q5 q17) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6
        (q17.run (q22.run i))) q27 (Rep.reidx (Rep.reidx q7 q17) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z _ (fun i => q8 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx q9 q17) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q29 (@Transfer.tr_std q22.stage ℕ 1) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat z 1) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (z + 1) _ (fun i => q8 (q17.run (q22.run i)) + 1) q28 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Sheet) q12 _ A _ (fun i => q10 (q17.run (q22.run i))) q32 (Rep.reidx (Rep.reidx q11 q17) q22) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q12 _ B _ (fun i => q13 (q17.run (q22.run i))) q33 (Rep.reidx
        (Rep.reidx q14 q17) q22) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (shrinkSheet._proof_1 m n t (z + 1) A B) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q12 _ q25 _ (fun i => packBit (q2 (q17.run
        (q22.run i))) (q4 (q17.run (q22.run i))) (q6 (q17.run (q22.run i))) (q8 (q17.run (q22.run i)) + 1) (q10 (q17.run (q22.run i))) (q13 (q17.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q35 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q26 (@Rep.reidx _ _ _ i q18 q19 q22)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _
        (fun i => (q18 (q22.run i)).val) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q5 q17) q22) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q23 q39 q24 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hval j) _ (fun i => (q23 i).val) q38 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 q25 (hval i) (hval j)) _ q42 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _
        (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q11 q17) q22)) (Rep.reidx (Rep.reidx q3 q17) q22)) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q12 _ (endRow m A) _ (fun (i : ShelfModel.Sample) (i_1 j : ℕ) => q10 (q17.run (q22.run i)) (q2 (q17.run (q22.run i))) j - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat
        (nat_lit 0) + i_1)) (q10 (q17.run (q22.run i)) i_1 j)) (@Transfer.Prog.models_empty q22.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q18 (q22.run i)).val) q65 q37 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q23 i).val) q66 q41 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 (endRow m A) (hval i) (hval j)) _ q67 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q44 _ (fun (i : ShelfModel.Sample) => q10 (q17.run (q22.run i)) (q2 (q17.run (q22.run i))) (q23 i).val - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat
        (nat_lit 0) + Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i)))) (q10 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val)) (@Transfer.Prog.models_empty q22.stage) q68 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q7 q17) q22) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt t) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast t) _ (fun i => Nat.cast (q6 (q17.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q72 :);
        have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ B _ _
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q14 q17) q22)) (Rep.reidx (Rep.reidx q5 q17) q22)) (Rep.reidx (Rep.reidx q3 q17) q22)) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q12 _
        (endCol m n B) _ (fun (i : ShelfModel.Sample) (i_1 j : ℕ) => q13 (q17.run (q22.run i)) i_1 (q4 (q17.run (q22.run i))) - HSMul.hSMul (α := ℤ) (Nat.cast (q2 (q17.run (q22.run i)) + j)) (q13 (q17.run (q22.run i)) i_1 j))
        (@Transfer.Prog.models_empty q22.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q18 (q22.run i)).val) q93 q37 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hval j) _ (fun i => (q23 i).val) q94 q41 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 (endCol m n B) (hval i) (hval j)) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        Letter) q69 _ q45 _ (fun (i : ShelfModel.Sample) => q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q4 (q17.run (q22.run i))) - HSMul.hSMul (α := ℤ) (Nat.cast (q2 (q17.run
        (q22.run i)) + (q23 i).val)) (q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val)) q73 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (scaleLetter._proof_1
        (hnatCast t) q45) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q46 _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast (q6 (q17.run (q22.run i)))) (q13 (q17.run (q22.run i)) (Fin.val
        (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q4 (q17.run (q22.run i))) - HSMul.hSMul (α := ℤ) (Nat.cast (q2 (q17.run (q22.run i)) + (q23 i).val)) (q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18
        (q22.run i))) (q23 i).val))) q70 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 Letter Pi.instAdd q44 q46) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q47 _ (fun
        (i : ShelfModel.Sample) => q10 (q17.run (q22.run i)) (q2 (q17.run (q22.run i))) (q23 i).val - HSMul.hSMul (α := ℤ) (Nat.cast (OfNat.ofNat (nat_lit 0) + Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i)))) (q10 (q17.run
        (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val) + HSMul.hSMul (α := ℤ) (Nat.cast (q6 (q17.run (q22.run i)))) (q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18
        (q22.run i))) (q4 (q17.run (q22.run i))) - HSMul.hSMul (α := ℤ) (Nat.cast (q2 (q17.run (q22.run i)) + (q23 i).val)) (q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val)))
        (@Transfer.Prog.models_empty q22.stage) q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt z) _ q29 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast z) _
        (fun i => Nat.cast (q8 (q17.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 A (hval i) (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ A _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q11 q17) q22)) q37) q41) :); have q105 := (Transfer.Prog.models_push _
        (fun ρ => Letter) q69 _ q48 _ (fun i => q10 (q17.run (q22.run i)) (q18 (q22.run i)).val (q23 i).val) (@Transfer.Prog.models_empty q22.stage) q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 B (hval i)
        (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ B _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx q14 q17) q22)) q37) q41) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q49 _ (fun i => q13 (q17.run (q22.run i)) (q18 (q22.run i)).val (q23 i).val) q73 q106 :);
        have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (scaleLetter._proof_1 (hnatCast t) q49) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q50 _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast
        (q6 (q17.run (q22.run i)))) (q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val)) q105 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 Letter Pi.instAdd q48 q50) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q51 _ (fun (i : ShelfModel.Sample) => q10 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i)))
        (q18 (q22.run i))) (q23 i).val + HSMul.hSMul (α := ℤ) (Nat.cast (q6 (q17.run (q22.run i)))) (q13 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val)) q103 q110 :);
        have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (scaleLetter._proof_1 (hnatCast z) q51) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Letter) q69 _ q52 _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast
        (q8 (q17.run (q22.run i)))) (q10 (q17.run (q22.run i)) (Fin.val (n := q2 (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val + HSMul.hSMul (α := ℤ) (Nat.cast (q6 (q17.run (q22.run i)))) (q13 (q17.run (q22.run i)) (Fin.val (n := q2
        (q17.run (q22.run i))) (q18 (q22.run i))) (q23 i).val))) q101 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 Letter Pi.instAdd q47 q52) _ q113 :); have q115 := (Transfer.tr_eq _ _ (letter q25 (hval i)
        (hval j)) _ _ _ q43 q114 :); have q119 := (fun (q116 : ShelfModel.Sample) => let q117 := (q17.run (q22.run q116) :); (@q0 (q2 q117) (q4 q117) (q6 q117) (q8 q117) (q10 q117) (q13 q117) (q18 (q22.run q116)) (q23 q116) :) :);
        (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q115 q119) :) :); (Transfer.discharge _ _ (HFin n) _ _ q21 q121 :) :); (Transfer.discharge _ _ (HFin m) _ _ q16 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Sheet) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q127 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q133 :)
      exact Transfer.doneClose _ _ q135); rename_i qc1 qc0; clear m n qc1 qc0 expansion t z ht hz A B i j; intro m n t z A B i j)
  simp [packBit,mul_add]

lemma expansion_zero (h : R.Rules k) (hd : d ≤ k)
    {t : ℕˢ} (ht : G.Mod t) (A B : Hy Sheet) :
    R.block d m n (shrinkSheet m n t 0 A B) =
      R.block d m n A + num t ht • R.block d m n B := by
  refine Hom.entry_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (fun i j => ?_)
  simp only [Hom.entry_add,entry_smul,block_entry,← h.scale hd,← h.add hd]
  congr 1
  unfold num
  dsimp
  (suffices q0 : ∀ {m n t : ℕ} (A B : Sheet) (i : Fin m) (j : Fin n), packBit m n t (OfNat.ofNat (nat_lit 0)) A B i.val j.val = A i.val j.val + HSMul.hSMul (α := ℤ) (Nat.cast t) (B i.val j.val) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q22 := shrinkSheet m n t 0 A B
      let q38 := letter B (hval i) (hval j)
      let q39 := scaleLetter (hnatCast t) q38
      have q40 := @instAddHy._proof_1 Letter Pi.instAdd (letter A (hval i) (hval j)) q39
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q64 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q62 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 t q6) => have q60 := (fun
        (q8 : ShelfModel.Sample → Sheet) (q9 : Rep q1 A q8) => have q58 := (fun (q10 : ShelfModel.Sample → Sheet) (q11 : Rep q1 B q10) => have q57 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i)))
        (q16 : Rep q14.stage i q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q5 q14) :); have q18 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q17 :); have q56 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Fin (q4 (q14.run (q19.run i)))) (q21 : Rep q19.stage j q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ (fun i => q2 (q14.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q14) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q14.run
        (q19.run i))) q23 (Rep.reidx (Rep.reidx q5 q14) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6 (q14.run (q19.run i))) q24 (Rep.reidx (Rep.reidx q7 q14) q19) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q25 (@Transfer.tr_std q19.stage ℕ 0) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ A _ (fun i => q8 (q14.run
        (q19.run i))) q26 (Rep.reidx (Rep.reidx q9 q14) q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ B _ (fun i => q10 (q14.run (q19.run i))) q27 (Rep.reidx (Rep.reidx q11 q14) q19) :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (shrinkSheet._proof_1 m n t 0 A B) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ q22 _ (fun i => packBit (q2 (q14.run (q19.run i))) (q4 (q14.run
        (q19.run i))) (q6 (q14.run (q19.run i))) 0 (q8 (q14.run (q19.run i))) (q10 (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m i) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q23 (@Rep.reidx _ _ _ i q15 q16 q19)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q15 (q19.run i)).val) q30 q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q14.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q5 q14) q19) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => Fin ρ.2) (HFin n) _ j _ q20 q33 q21 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i =>
        (q20 i).val) q32 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 q22 (hval i) (hval j)) _ q36 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 A (hval i) (hval j)) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q9 q14) q19)) q31) q35) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ (letter A (hval i) (hval j)) _ (fun i => q8 (q14.run (q19.run i)) (q15 (q19.run i)).val (q20 i).val) (@Transfer.Prog.models_empty q19.stage) q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6 (q14.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q7 q14) q19) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt t) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast t) _ (fun i => Nat.cast (q6 (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q44 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (letter._proof_1 B (hval i) (hval j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ _
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q11 q14) q19)) q31) q35) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ q38 _ (fun i => q10 (q14.run (q19.run i)) (q15 (q19.run i)).val
        (q20 i).val) q45 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (scaleLetter._proof_1 (hnatCast t) q38) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ q39 _ (fun
        (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast (q6 (q14.run (q19.run i)))) (q10 (q14.run (q19.run i)) (Fin.val (n := q2 (q14.run (q19.run i))) (q15 (q19.run i))) (q20 i).val)) q42 q48 :); have q50 := (Transfer.tr_eq _ _
        (letter q22 (hval i) (hval j)) _ _ _ q37 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q49) :); have q54 := (fun (q51 : ShelfModel.Sample) => let q52 := (q14.run (q19.run q51) :); (@q0 (q2 q52) (q4 q52) (q6 q52) (q8 q52) (q10 q52) (q15
        (q19.run q51)) (q20 q51) :) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q50 q54) :) :); (Transfer.discharge _ _ (HFin n) _ _ q18 q56 :) :); (Transfer.discharge _ _ (HFin m) _ _ q13 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
      exact Transfer.doneClose _ _ q68); rename_i qc1 qc0; clear m n qc1 qc0 expansion_zero t ht A B i j; intro m n t A B i j)
  simp [packBit]
end

lemma succMod (hm : G.Mod m) : G.Mod (↑(m+1 : ℕˢ)) := by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : (Hy ℝ) := hnatCast m + 1
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Tropic.Step.one q5
                                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                     let q10 := Tropic.Step.two q5
                                                                     have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast m) }) 2 (hnatCast m) 7 rfl rfl
                                                                     have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast m) }) 0 q6 7 rfl rfl
                                                                     have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast m) }) 1 q2 7 rfl rfl
                                                                     have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                                     have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                     have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast m) }) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 7 1)))))) 7 rfl rfl
                                                                     have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _
                                                                       (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                                                                       (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast m)) => have q19 := (Tropic.Lin.plus _ _ _ _
                                                                       (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2))
                                                                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                       (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 hm q22 (Tropic.Mag.rootMark q5
                                                                       (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                                                       (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                     exact Classical.byContradiction q27)

/-- Rectangle compression, in one shape. -/
lemma score_step [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hm : G.Mod m) (hn : G.Mod n)
    (A B : Hy Sheet) (hl : G.Mod l) (lp : 0 < l) (z : G.R)
    (hz : ∀ t x : ℕˢ, t < l → x ≤ m+n →
      R.score d m n hm hn (shrinkSheet m n t x A B) ≤ z) :
    (G.res l-1) * (G.res m * R.score d (m+1) n (succMod hm) hn A +
      G.res n * R.score d m (n+1) hm (succMod hn) B) ≤
      G.res l * ((G.res m + G.res n + 1) * z) := by

  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  have := Scale.small_hFin hl
  have : Nonempty (HFin l) := by (suffices q0 : ∀ {l : ℕ}, 0 < l → Nonempty (Fin l) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                       have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 < ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q2
                                       (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_nonempty
                                       (HFin l) _ q10) (fun (q11 : ShelfModel.Sample) => q0 (q8 q11)) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ lp _ q6 q13 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                     exact Transfer.doneClose _ _ q16); clear l score_step hl lp hz this; intro l lp); exact ⟨⟨_,lp⟩⟩
  have l1 : 1 ≤ (l : ℝˢ) := by (suffices q0 : ∀ {l : Nat}, @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) l → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1)
                                  (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast l) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q17 := (fun
                                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 l q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
                                     (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q2 (q7.run i))
                                     (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast l) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                     (fun ρ => ℝ) (fixed ℝ) _ (hnatCast l) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13
                                     (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ lp _ q6 q16 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                   exact Transfer.doneClose _ _ q19); rename_i qc0; clear l score_step hl lp hz qc0 this; intro l lp); exact_mod_cast lp
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (row_bound h hd hm hn (succMod hm) A)
      (col_bound h hd hm hn (succMod hn) B)) (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Hy ℝ) := hnatCast l
                                                  let q3 := Scale.res G q2 - 1
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q3)
                                                  let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G q2)) (@Scale.R.val G 1)
                                                  let q8 := Tropic.Step.zero q5
                                                  let q9 := q2 - Scale.R.val (Scale.res G q2)
                                                  let q10 := Tropic.Step.one q5
                                                  let q11 := Tropic.Op.sub q5 q10 q2
                                                  let q12 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q7) (Tropic.fork q5 2 (fun h => q8) fun h => q9))
                                                                                     (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q10) fun h => Scale.R.val (Scale.res G q2)) (Tropic.fork q5 6 (fun h => q11) fun h => q2)) }
                                                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q8 13 rfl rfl)
                                                    (Tropic.Op.subRow q5 q8 q7)
                                                  have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                  have q15 := Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q5 q12 2 q8 13 rfl rfl) rfl
                                                  let q17 := Tropic.Step.two q5
                                                  have q19 := Tropic.spot_intro q5 q12 5 (Scale.R.val (Scale.res G q2)) 13 rfl rfl
                                                  have q20 := Tropic.Op.subRow q5 (Scale.R.val (Scale.res G q2)) q10
                                                  have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) _ _ q19 q20
                                                  have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 6 q11 13 rfl rfl) q2 _
                                                    (@Tropic.spot_intro q5 q12 7 q2 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) (@Tropic.Op.subRow q5 q10 q2)) _ (@Tropic.Lin.radd q5 q12 q9 _
                                                    (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) _ _ q19 q2 _ (@Tropic.spot_intro q5 q12 7 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                  have q23 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q10 q2) l1
                                                  have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q12 6 q11 13 rfl rfl) q23
                                                  have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q10 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) hl)
                                                  have q47 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))))) 13 rfl rfl
                                                  have q54 := fun (q1 : ¬0 ≤ q3) => have q29 := (fun (q28 : Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q3) q28) :); have q31 := (fun
                                                    (q18 : ¬Tropic.Promo q5 true q7 q9) => have q25 := (Tropic.Lin.ofNotPromo q5 q12 q7 true q9 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) q18 :);
                                                    have q26 := (Tropic.Lin.plus q5 q12 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q25 :);
                                                    have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q22) _ q26 :); (Tropic.Lin.finish q5 q12 true q7 false (Tropic.Pack.spot (Nat.pow 13 1))
                                                    (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q27 0
                                                    (@Tropic.checked q5 q12 _ 13 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q35 := (fun (q33 : Tropic.Good q5 false false q7) =>
                                                    have q34 := (@Iff.mpr _ (Tropic.Good q5 true false q7) (@RTrop.le G 0 q3) (Tropic.Step.of_zero q5 q7 false q33) :); (q1 q34 :) :); have q40 := (fun (q37 : @Eq (NSA.Obj.El (fixed ℝ))
                                                    (@Scale.R.val G 0) (Scale.R.val q3)) => have q38 := (Tropic.Step.of_zero q5 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q7) q37) :); have q39 := (@Iff.mpr _ (Tropic.Good q5 true false q7)
                                                    (@RTrop.le G 0 q3) q38 :); (q1 q39 :) :); have q41 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr (@Iff.refl _) q40) :); have q43 := (fun (q36 : ¬Tropic.Cmp q5
                                                    (Scale.v G) q10 q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (@Iff.refl _) q41 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q5
                                                    (Scale.v G)) :); have q49 := (fun (q16 : Tropic.Cmp q5 q17 q6 q7) => have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q17 q7 _
                                                    (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) q32 q35 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q17 q6 _
                                                    (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) q16 (@Tropic.Step.cmp_link q5 _ q10 q6 (Classical.byContradiction q43)
                                                    (Tropic.Step.cmp_z _ _ _ _ q44)) (@Tropic.Mag.twoMark q5 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 q9 13 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q12 4 q10 13 rfl rfl) q44 (Tropic.Step.cmp_link _ q17 _ _ q32 q35) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :) :);
                                                    have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 1 q7 13 rfl rfl) q49 :); have q51 := (@Tropic.Lin.plus.{0} q5 q12 false q6 (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 13 2))) q15 (Tropic.Pack.spot (Nat.pow 13 1)) q50 :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
                                                    (Tropic.Step.cmp_z _ _ _ _ q44) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q51) 0
                                                                                           (@Tropic.checked q5 q12 _ 13 rfl rfl) q52 :)
                                                  exact Classical.byContradiction q54))).trans ?_
  conv_rhs =>
    lhs; rw [← hcard_hFin l]
  conv_rhs =>
    rhs; lhs; rw [← hcard_hFin m,← hcard_hFin n]
  conv_lhs => lhs; rw [← hcard_hFin l]
  refine compress (lr := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_points I) (legal_auto m I)) (legal_auto 0 I)) (plot_proof fun i => zeroMod G)) (plot_proof fun i => hm))
    (lc := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_points I) (legal_auto n I)) (legal_auto m I)) (plot_proof fun i => hm)) (plot_proof fun i => hn))
    (lt := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_points I) (legal_auto l I)) (legal_auto 0 I)) (plot_proof fun i => zeroMod G)) (plot_proof fun i => hl)) _ _ _ _ _ _ ?_ (points 0 (zeroMod G) hl)
    (pts_inj ..) z ?_ ?_ ?_
  · intro i j e
    have eqn : 0 + hval i = m + hval j := hnatCast_inj.mp (congrArg Subtype.val e)
    (suffices q0 : ∀ {m : ℕ} (i : Fin m) {n : ℕ} (j : Fin n), 0 + i.val = m + j.val → False from (by
        set_option backward.isDefEq.respectTransparency false in
        have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q37 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q35 := (fun (q9 : ShelfModel.Sample → ℕ)
          (q10 : Rep q6.stage n q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q9 (@Transfer.Prog.models_empty q6.stage) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :);
          have q34 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → Fin (q9 (q13.run i))) (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℕ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q6.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
          (Rep.reidx (Rep.reidx q3 q6) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ (fun i => q7 (q13.run i)) q17 (Rep.reidx q8 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hval._proof_1 m i) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q13.run i)).val) q16 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat 0 (hval i)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q9 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q10 q13) :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q14 q22 q15 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (hval j) _ (fun i => (q14 i).val) q17 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m (hval j)) _ q25 :); have q32 := (fun (q27 : Reidx q13.stage)
          (q28 : ∀ (i : ShelfModel.Sample), 0 + (q7 (q13.run (q27.run i))).val = q2 (q6.run (q13.run (q27.run i))) + (q14 (q27.run i)).val) => have q30 := (fun (q29 : ShelfModel.Sample) => q0 _ _ (q28 q29) :);
          have q31 := (Transfer.finish _ _ (@Transfer.tr_const q27.stage False) q30 :); (Transfer.doneBase q27.stage _ q31 :) :); (Transfer.dischargeProof _ _ _ eqn _ (Transfer.tr_eq _ _ _ _ _ _ q21 q26) q32 :) :); (Transfer.discharge _ _
          (HFin n) _ _ q12 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q35 :) :); (Transfer.discharge _ _ (HFin m) _ _ q5 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
        exact Transfer.doneClose _ _ q40); rename_i qc2 qc1 _; clear m n score_step hm hn hz qc2 qc1 i j e eqn; intro m i n j eqn); omega
  · intro p i
    unfold points
    rw [← expansion h hd]
    exact hz _ _ (by simpa using val_lt p) (by (suffices q0 : ∀ {m : ℕ} (i : Fin m) {n : ℕ}, 0 + i.val + 1 ≤ m + n from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q30 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                     (q6.run i))) (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q6.stage)
                                                     (@Transfer.tr_std q6.stage ℕ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                     (Rep.reidx q3 q6) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ q7 q12 q8 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m i) _ q13 :);
                                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) q11 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@instAddHy._proof_1 ℕ instAddNat 0 (hval i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (0 + hval i) _ (fun i => 0 + (q7 i).val)
                                                     (@Transfer.Prog.models_empty q6.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q6.stage ℕ 1) :);
                                                     have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (0 + hval i) 1) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                     (0 + hval i + 1) _ (fun i => 0 + (q7 i).val + 1) (@Transfer.Prog.models_empty q6.stage) q19 :); have q28 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q6.stage n q9) =>
                                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q9 q12 q10 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m n) _ q21 :);
                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + n) _ (fun i => q2 (q6.run i) + q9 i) q20 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                     ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q6.run q25)) (q7 q25) (q9 q25) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q24 q26) :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q28 :) :); (Transfer.discharge _ _ (HFin m) _ _ q5 q30 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                   exact Transfer.doneClose _ _ q33); rename_i qc2 qc1 _; clear m n score_step hm hn hz qc2 qc1 i; intro m i n); omega)
  · intro p j
    unfold points
    rw [← expansion h hd]
    exact hz _ _ (by simpa using val_lt p) (by (suffices q0 : ∀ {m n : ℕ} (j : Fin n), m + j.val + 1 ≤ m + n from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                                                     have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :);
                                                     have q28 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i))) (q10 : Rep q8.stage j q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
                                                     (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i))
                                                     (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q9 q12 q10 :);
                                                     have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q9 i).val) q11 q14 :);
                                                     have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m (hval j)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + hval j) _
                                                     (fun i => q2 (q8.run i) + (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17
                                                     (@Transfer.tr_std q8.stage ℕ 1) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (m + hval j) 1) _ q18 :); have q20 := (Transfer.Prog.models_push _
                                                     (fun ρ => ℕ) (fixed ℕ) _ (m + hval j + 1) _ (fun i => q2 (q8.run i) + (q9 i).val + 1) (@Transfer.Prog.models_empty q8.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q11 (Rep.reidx q5 q8) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m n) _ q21 :);
                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + n) _ (fun i => q2 (q8.run i) + q4 (q8.run i)) q20 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                     ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q8.run q25)) (q4 (q8.run q25)) (q9 q25) :); (Transfer.doneBase q8.stage _
                                                     (Transfer.finish _ _ q24 q26) :) :); (Transfer.discharge _ _ (HFin n) _ _ q7 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                   exact Transfer.doneClose _ _ q33); rename_i qc2 qc1 _; clear m n score_step hm hn hz qc2 qc1 j; intro m n j); omega)
  · intro p
    unfold points
    rw [← expansion_zero h hd]
    exact hz _ _ (by simpa using val_lt p) (by (suffices q0 : ∀ {m n : ℕ}, 0 ≤ m + n from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q19 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                     have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                     have q15 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q7 q5 :);
                                                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + n) _ (fun i =>
                                                     q2 i + q4 i) q6 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :);
                                                     (Transfer.doneBase q1 _ (Transfer.finish _ _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                                   exact Transfer.doneClose _ _ q19); rename_i qc2 qc1 _; clear m n score_step hm hn hz qc2 qc1; intro m n); omega)

end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
