-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Send

/-!
# Station image costs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

variable (u : Setup)

theorem send_ht {A : u.d.R} (h : A.Good u.d.n) :
    u.params.ht (u.send A) ≤ₐ[2] std (A.cost u.d.n) := by
  obtain ⟨s,hs,a⟩ := h.supp
  have hn := OAI.NumberTheory.ShaFiniteness.Fits.large u.d.S (n := u.d.n)
  have st := (Op.st_div_of_small hn (OAI.NumberTheory.ShaFiniteness.Fits.small (S := u.d.S))).add
    ((Op.st_std_div hn (Real.log ((s.ncard:ℝ)+1))).add h.hasSt)
  rw [←add_div, ←add_div, zero_add, zero_add] at st
  refine (show (_ : ℝˢ) ≤ₐ[2] _ from .of_le ?_).trans
    ((st.le (HasSt.of_std _)).mp le_rfl)
  refine div_le_div_of_nonneg_right ?_ (Op.cast_nonneg u.d.n)
  have ne := u.d.ne
  have f : HFinite u.d.S := inferInstance
  have g : HFinite u.h.I := inferInstance
  have b := A.bdd_logHouse
  have c := A.logHouse_nonneg
  (suffices q0 : ∀ (capture : Type), (Nonempty capture) → (Finite capture) → ∀ (x21 : Type), (Finite x21) → ∀ {x23 : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (∀ (i j : capture) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v
     (DFunLike.coe (x23 i j).coeff g)‖ ≤ Real.exp (sInf {c | 0 ≤ c ∧ ∀ (i j : capture) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe
                                                           (x23 i j).coeff g)‖ ≤ Real.exp c})) → (0 ≤ sInf {c | 0 ≤ c ∧ ∀ (i j : capture) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe
                                                                                                              (x23 i j).coeff g)‖ ≤ Real.exp c}) → (∀ (i j : capture) (g : Gate), DFunLike.coe
     (x23 i j).coeff g ≠ 0 → g ∈ s) → ∀ (x27 : Gate → x21 ≃ x21), @LE.le ℝ Real.partialOrder.toLE (@rowHt ((field u.d).K) (x21 × capture) (x21 × capture) ((field u.d).field) (Represent.send x27 x23)) (@HAdd.hAdd ℝ ℝ ℝ
     (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (Real.log (Nat.cast (Nat.card capture))) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (Real.log (Nat.cast (Set.ncard s) + 1))
     (sInf {c | 0 ≤ c ∧ ∀ (i j : capture) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (x23 i j).coeff g)‖ ≤ Real.exp c}))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.d.S
      let q22 := opObj q5 u.d.K Gate
      let q24 := fixed ℝ
      let q53 := (params u).k
      let q54 := (params u).L
      let q73 : (Hy ℝ) := hnatCast (hcard q5)
      let q74 := hlog q73
      let q75 := std (Real.log (Nat.cast (Set.ncard s) + 1)) + Op.logHouse A
      have q76 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd q74 q75
      have q83 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd (std (Real.log (Nat.cast (Set.ncard s) + 1))) (Op.logHouse A)
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q107 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q6.run i))) =>
        have q8 := (Transfer.tr_fact (IsHFinite q5) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) :); have q106 := (fun
        (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q9.run i)))) => have q104 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage u.h.I q11) => have q13 := (Transfer.tr_fact (IsHFinite u.h.I) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ q11 (@Transfer.Prog.models_empty _) q12)) :); have q103 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), Finite (q11
        (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q9.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q14) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q9.run (q14.run i)))) q16 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q17 :); have q102 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q6.run (q9.run (q14.run (q19.run i))))) (q2 (q6.run (q9.run (q14.run (q19.run i)))))
        (MonoidAlgebra u.d.K Gate)) (q21 : Rep q19.stage A q20) => have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.logHouse._proof_1 q5 u.d.K Gate u.d.field A) _ (@Transfer.Prog.models_push _ _ _ q22 _ A _ q20
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q14) q19)) q21) :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q9) q14) q19 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q9.run (q14.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q22 _ A _ q20 q26 q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (Op.logHouse A) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run i))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 i i_1 j).coeff g)‖ ≤ Real.exp c}) q27 q23 :); have q29 := (@Transfer.Prog.tr_readProp q19.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => ℝ) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q22
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) A) (Op.logHouse A)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run (q14.run
        (q19.run i))))⟩, q20 i⟩, sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run i))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 i i_1 j).coeff g)‖ ≤ Real.exp c}⟩) q28 :); have q101 := (fun
        (q30 : Reidx q19.stage) (q31 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run i)))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run i) i_1 j).coeff g)‖ ≤ Real.exp
        (sInf {c | 0 ≤ c ∧ ∀ (i_2 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run i)))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run i) i_2 j).coeff g)‖ ≤ Real.exp c})) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage ℝ 0) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Op.logHouse._proof_1 q5 u.d.K Gate u.d.field A) _ (@Transfer.Prog.models_push _ _ _ q22 _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ _ _ q25 q30))
        (@Rep.reidx _ q22 _ A q20 q21 q30)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (Op.logHouse A) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run i)))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run i) i_1 j).coeff g)‖ ≤ Real.exp c}) q32 q33 :);
        have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q19) q30 :); have q100 := (fun (q36 : Reidx q30.stage)
        (q37 : ∀ (i : ShelfModel.Sample), 0 ≤ sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run i))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run
                                                      (q36.run i)) i_1 j).coeff g)‖ ≤ Real.exp c}) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q9.run (q14.run (q19.run (q30.run
        (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q25 q30) q36) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q22 _ A _
        (fun i => q20 (q30.run (q36.run i))) q38 (Rep.reidx (@Rep.reidx _ q22 _ A q20 q21 q30) q36) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q39 :);
        have q99 := (fun (q41 : Reidx q36.stage) (q42 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run i)))))))) (g : Gate), DFunLike.coe (q20 (q30.run (q36.run
        (q41.run i))) i_1 j).coeff g ≠ 0 → g ∈ s) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type Gate) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q11 (q14.run (q19.run (q30.run (q36.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q44 q36) q41) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q11 (q14.run (q19.run (q30.run (q36.run (q41.run i)))))) q45 (Rep.reidx (Rep.reidx q44 q36) q41) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q11 (q14.run (q19.run (q30.run (q36.run (q41.run i))))) ≃ q11 (q14.run (q19.run (q30.run (q36.run
        (q41.run i)))))) q43 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q97 := (fun (q50 : Reidx q41.stage) (q51 : (i : ShelfModel.Sample) → Gate → q11 (q14.run (q19.run (q30.run (q36.run
        (q41.run (q50.run i)))))) ≃ q11 (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))) (q52 : Rep q50.stage u.h.move q51) => have q55 := (@Transfer.tr_std q50.stage StationField (field u.d) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q53 _ (fun i => field u.d) (@Transfer.Prog.models_empty q50.stage) q55 :); have q57 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q25 q30) q36) q41) q50 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q11 (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i)))))))
        (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q44 q36) q41) q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q6.run (q9.run (q14.run (q19.run (q30.run
        (q36.run (q41.run (q50.run i))))))))) q58 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => q11 (q14.run (q19.run
        (q30.run (q36.run (q41.run (q50.run i)))))) × q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))) q56 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q54 _ (fun i => q11 (q14.run
        (q19.run (q30.run (q36.run (q41.run (q50.run i)))))) × q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))) q61 q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i =>
        q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))) (@Transfer.Prog.models_empty q50.stage) q57 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q36) q41) q50 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q11 (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) (Arr
        (fixed Gate) (HPerm u.h.I)) _ u.h.move _ q51 q65 q52 :); have q67 := (Rep.reidx (@Rep.reidx _ q22 _ A _ (Rep.reidx (@Rep.reidx _ q22 _ A q20 q21 q30) q36) q41) q50 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q22 _ A _ (fun i => q20 (q30.run (q36.run (q41.run (q50.run i))))) q66 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u A) _ q68 :);
        have q70 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q53 q54 q54) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q53) q54) q54) (send u A) (fun i => ⟨⟨⟨PUnit.unit, field u.d⟩, q11 (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i)))))) × q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run
        (q41.run (q50.run i))))))))⟩, q11 (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i)))))) × q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))⟩) (fun i => Represent.send (q51 i) (q20 (q30.run
        (q36.run (q41.run (q50.run i)))))) q62 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q53 q54 q54 (send u A)) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (NF.ht (send u A)) _
        (fun i => rowHt (Represent.send (q51 i) (q20 (q30.run (q36.run (q41.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) q71 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q5) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q50.stage) q57) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q5) _ (fun i => Nat.card (q2 (q6.run (q9.run (q14.run
        (q19.run (q30.run (q36.run (q41.run (q50.run i)))))))))) (@Transfer.Prog.models_empty q50.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard q5)) _ q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q73 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))))) (@Transfer.Prog.models_empty q50.stage) q79 :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q73) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q74 _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q6.run (q9.run (q14.run (q19.run (q30.run
        (q36.run (q41.run (q50.run i)))))))))))) (@Transfer.Prog.models_empty q50.stage) q81 :); have q84 := (@Transfer.tr_std q50.stage ℝ (Real.log (Nat.cast (Set.ncard s) + 1)) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q24 _ (std (Real.log (Nat.cast (Set.ncard s) + 1))) _ (fun i => Real.log (Nat.cast (Set.ncard s) + 1)) (@Transfer.Prog.models_empty q50.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Op.logHouse._proof_1 q5 u.d.K Gate u.d.field A) _ (@Transfer.Prog.models_push _ _ _ q22 _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q50.stage) q57) q67) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (Op.logHouse A) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run (q36.run (q41.run
                (q50.run i)))) i_1 j).coeff g)‖ ≤ Real.exp c}) q85 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q75 _ (fun i => Real.log (Nat.cast
        (Set.ncard s) + 1) + sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run (q36.run (q41.run
                                     (q50.run i)))) i_1 j).coeff g)‖ ≤ Real.exp c}) q82 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q87) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (q74 + q75) _ (fun i => Real.log (Nat.cast
        (Nat.card (q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))))) + (Real.log (Nat.cast
        (Set.ncard s) + 1) + sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run i))))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (q20 (q30.run (q36.run (q41.run
                                     (q50.run i)))) i_1 j).coeff g)‖ ≤ Real.exp c})) q72 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q88) :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q89 :);
        have q95 : (∀ (q91 : ShelfModel.Sample), rowHt (Represent.send (q51 q91) (q20 (q30.run (q36.run (q41.run (q50.run q91)))))) ≤ Real.log (Nat.cast (Nat.card (q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run
          (q50.run q91))))))))))) + (Real.log (Nat.cast (Set.ncard s) + 1) + sInf {c | 0 ≤ c ∧ ∀ (i j : q2 (q6.run (q9.run (q14.run (q19.run (q30.run (q36.run (q41.run (q50.run q91))))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v
                                                                                     (DFunLike.coe (q20 (q30.run (q36.run (q41.run (q50.run q91)))) i j).coeff g)‖ ≤ Real.exp c})) := (fun (q91 : ShelfModel.Sample) => let q92 := (q19.run
        (q30.run (q36.run (q41.run (q50.run q91)))) :); let q93 := (q14.run q92 :); (q0 _ (q7 (q9.run q93)) (q10 q93) _ (q15 q92) (q31 (q36.run (q41.run (q50.run q91)))) (q37 (q41.run (q50.run q91))) (q42 (q50.run q91)) (q51 q91) :) :);
        (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q90 q95) :) :); (Transfer.discharge _ _ (Arr (fixed Gate) (HPerm u.h.I)) _ _ q49 q97 :) :); (Transfer.dischargeProof _ _ _ a _ q40 q99 :) :);
        (Transfer.dischargeProof _ _ _ c _ q35 q100 :) :); (Transfer.dischargeProof _ _ _ b _ q29 q101 :) :); (Transfer.discharge _ _ q22 _ _ q18 q102 :) :); (Transfer.dischargeProof _ _ _ g _ q13 q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q104 :) :); (Transfer.dischargeProof _ _ _ f _ q8 q106 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ q3) q107 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q109 :)
      exact Transfer.doneClose _ _ q111); clear A h a st ne f g b c; intro capture ne f capture g A b c a capture)
  exact Represent.send_ht _ _ c b s hs a

def Clears (x : Hy u.d.K) (A : u.params.mat) (b : ℝ) :=
  Transfer.Prog.readProp ((_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) × u.d.K) × ℕ) (fun ρ => Clear
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (b * Nat.cast (delta% ρ.2))) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2))
    ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) × u.d.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2))
    ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (fun ρ => u.d.K) (fixed u.d.K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2))
    ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (Params.mat (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) A) x) (delta% u.d.6))

theorem send_clear {A : u.d.R} (h : A.FiniteSupport)
    {x : Hy u.d.K} (hx : x ≠ 0) (g : (Op.scalar x : u.d.R).Good u.d.n)
    (k : (Op.scalar x * A).Good u.d.n)
    {b : ℝ} (bg : (Op.scalar x : u.d.R).cost u.d.n < b)
    (bk : (Op.scalar x * A).cost u.d.n < b) :
    u.Clears x (u.send A) b := by
  have pn := Op.cast_pos (OAI.NumberTheory.ShaFiniteness.Fits.large u.d.S (n := u.d.n))
  have l : (Op.scalar x : u.d.R).logHouse ≤ std b * (u.d.n : ℝˢ) :=
    (div_le_iff₀ pn).mp (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := Op.logHouse (S := u.d.S) (G := Gate) (Op.scalar x) / hnatCast u.d.n
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Op.sub q4 q2 (std b)
                             let q6 := std b - Op.logHouse (S := u.d.S) (G := Gate) (Op.scalar x) / hnatCast u.d.n
                             let q7 := max q6 0
                             let q8 := Tropic.Op.sub q4 q7 q6
                             let q9 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => std b) (Tropic.fork q4 2 (fun h => q2) fun h => q6)) (Tropic.fork q4 5
                               (Tropic.fork q4 4 (fun h => q8) fun h => q7) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q7 (Tropic.Step.zero q4)) fun h => Tropic.Step.zero q4)) }
                             have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 (std b) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (std b))
                             have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 3 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q2 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 (std b) 17 rfl rfl) (Tropic.Op.subRow q4 (std b) q2)
                             have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzNeg _ _ _ q11)
                             have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 4 q8 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q9 5 q7 17 rfl rfl) (Tropic.Op.subRow q4 q7 q6)
                             have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 7 _ 17 rfl rfl) q7 _
                               (Tropic.spot_intro q4 q9 5 q7 17 rfl rfl) (@Tropic.Op.subRow q4 q7 _)))
                             have q15 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q14)
                             have q16 := Tropic.spot_intro q4 q9 7 (Tropic.Step.zero q4) 17 rfl rfl
                             have q17 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                             have q18 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 q17)
                             let q20 := Tropic.Step.two q4
                             have q25 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 6 _ 17 rfl rfl) _ _ q16 q7 _ (Tropic.spot_intro q4 q9 5 q7 17 rfl rfl)
                               (@Tropic.Op.subRow q4 q7 _)))
                             let q30 := Tropic.Step.one q4
                             have q31 := Iff.mp (@HasSt.lt _ _ _ q3 _ _ _ _ b (@Op.Good.hasSt _ _ _ _ _ _ _ _ (@Script.numberField _) g) (@HasSt.of_std b)) bg
                             have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q34 := fun (q29 : ¬Tropic.Cmp q4 q20 q30 q7) => @Iff.mp _ (¬¬Grow 2 1 q7) (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q29)
                             have q37 := fun (q35 : Tropic.Good q4 false false q30) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q35)
                             have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37
                             have q40 := fun (q24 : ¬Tropic.Good q4 false false q8) => have q26 := (Tropic.Op.maxComp q4 q6 (Tropic.Step.zero q4) q24 :); have q27 := (Tropic.Lin.ofGood _ _ false q7 false _ _
                               (@Tropic.spot_intro q4 q9 6 _ 17 rfl rfl) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q16 rfl) (Tropic.Pack.spot
                               (Nat.pow 17 6)) q27 :); (Tropic.Lin.finish q4 q9 false q7 false (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q9 5 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q9 _ 17 rfl rfl) q38 :)
                             have q44 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q9 6 _ 17 rfl rfl) (Tropic.Op.maxY q4 q6 (Tropic.Step.zero q4))
                             have q50 := fun (q1 : ¬q2 ≤ std b) => have q23 := (fun (q21 : Tropic.Good q4 false false q5) => have q22 := (@Iff.mpr _ (Tropic.Good q4 true true q5) (Tropic.Op.leSub q4 q2 (std b))
                               (Tropic.Step.of_zero _ _ true q21) :); (q1 q22 :) :); have q42 := (fun (q19 : Tropic.Cmp q4 q20 q5 q8) => Tropic.Step.cmp_link _ _ _ _ q19 q23 (Classical.byContradiction q40) :);
                               have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q9 4 q8 17 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q43
                               (Tropic.Pack.spot (Nat.pow 17 6)) q44 :); have q48 := (fun (q46 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q4 q2 (std b)) q46) :);
                               (Tropic.Lin.finish q4 q9 true q5 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 17 4))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q45) 0 (@Tropic.checked q4 q9 _ 17 rfl rfl) q48 :)
                             exact Classical.byContradiction q50))
  have m : NF.ht (u.send (Op.scalar x * A)) ≤ std b * (u.d.n : ℝˢ) := by
    rw [←div_le_iff₀ pn]
    change u.params.ht _ ≤ _
    have k' := ((HasSt.of_std _).lt (HasSt.of_std _)).mp bk
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Params.ht (params u) (send u (Op.scalar x * A))
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Op.sub q4 q2 (std b)
     let q6 := max (Params.ht (params u) (send u (Op.scalar x * A)) - std (Op.cost u.d.n (Op.scalar x * A))) 0
     let q7 := std b - std (Op.cost u.d.n (Op.scalar x * A))
     let q8 := max q7 0
     let q9 := Tropic.Op.sub q4 q8 q7
     let q10 := Tropic.Op.sub q4 q8 (Tropic.Step.zero q4)
     let q11 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => std b) fun h => q2)) (Tropic.fork q4 3 (fun h => Params.ht (params u) (send u
                                        (Op.scalar x * A)) - std (Op.cost u.d.n (Op.scalar x * A))) (Tropic.fork q4 4 (fun h => std (Op.cost u.d.n (Op.scalar x * A))) fun h => Tropic.Op.sub q4 q6 (Params.ht (params u) (send u
                                        (Op.scalar x * A)) - std (Op.cost u.d.n (Op.scalar x * A)))))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q6) (Tropic.fork q4 7 (fun h => q7) fun h => q9)) (Tropic.fork q4 10 (Tropic.fork q4 9
       (fun h => q8) fun h => q10) (Tropic.fork q4 11 (fun h => Tropic.Step.zero q4) fun h => Tropic.Step.one q4))) }
     have q12 := Tropic.spot_intro q4 q11 3 (Params.ht (params u) (send u (Op.scalar x * A)) - std (Op.cost u.d.n (Op.scalar x * A))) 25 rfl rfl
     have q13 := Tropic.spot_intro q4 q11 4 (std (Op.cost u.d.n (Op.scalar x * A))) 25 rfl rfl
     have q14 := Tropic.Op.subRow q4 q2 (std (Op.cost u.d.n (Op.scalar x * A)))
     have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q4 q11 2 q2 25 rfl rfl) q14
     have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 25 rfl rfl) _ _ q12 q6 _ (@Tropic.spot_intro q4 q11 6 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 _))
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (std b) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q2 25 rfl rfl) (Tropic.Op.subRow q4 q2 (std b))
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (Tropic.Op.subRow q4 q8 q7)
     have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 11 _ 25 rfl rfl) q8 _
       (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (@Tropic.Op.subRow q4 q8 _)))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q7 _ (@Tropic.spot_intro q4 q11 7 q7 25 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q4 q11 1 (std b) 25 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q20
     have q22 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
     have q23 := Tropic.spot_intro q4 q11 11 (Tropic.Step.zero q4) 25 rfl rfl
     have q24 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
     have q25 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 (Tropic.Step.of_zero _ _ false q24)
     let q32 := Tropic.Step.two q4
     have q33 := Tropic.spot_intro q4 q11 12 (Tropic.Step.one q4) 25 rfl rfl
     have q40 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) _ _ q23 q8 _ (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (@Tropic.Op.subRow q4 q8 _)))
     have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q47 := fun (q44 : ¬Tropic.Cmp q4 q32 (Tropic.Step.one q4) q8) => @Iff.mp _ (¬¬Grow 2 1 q8) (@Iff.refl _) k' (@Iff.mpr _ _ (@Iff.refl _) q44)
     have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q32 (Tropic.Step.one q4) q6) (@Iff.refl _) (send_ht _ k)
     have q49 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q48)
     have q51 := fun (q39 : ¬Tropic.Good q4 false false q9) => have q41 := (Tropic.Op.maxComp q4 q7 (Tropic.Step.zero q4) q39 :); have q42 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) q41 :);
       have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 25 10)) q42 :);
       (Tropic.Lin.finish q4 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
          (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0
          (@Tropic.checked q4 q11 _ 25 rfl rfl) q49 :)
     have q55 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) (Tropic.Op.maxY q4 q7 (Tropic.Step.zero q4))
     have q57 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q11 5 _ 25 rfl rfl) (@Tropic.Op.maxX q4 _ _)
     have q59 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q23 (Tropic.Step.of_zero _ _ false q24)
     have q69 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.rootMark q4 q32)
     have q72 := fun (q70 : Tropic.Good q4 false false q10) => Tropic.Lin.finish q4 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))))
       (@Tropic.Lin.plus q4 q11 _ q8 _ q40 _ (@Tropic.Lin.plus q4 q11 _ q8 _ (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) _ (@Tropic.Lin.ofGood q4 q11 _ q8 _ q10 _ (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) q70))) 0
       (@Tropic.checked q4 q11 _ 25 rfl rfl) q49
     have q77 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 9)) 1))) 25 rfl rfl
     have q79 := fun (q74 : ¬Tropic.Cmp q4 q32 q8 q10) => have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11))
       (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 25 10)) q75 :);
       (Tropic.Lin.finish q4 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
          (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))))
          (Tropic.Lin.plus _ _ _ _ _ q40 _ q76) 0 q77 q49 :)
     have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) _ _ (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) (Classical.byContradiction q79) q49 (Tropic.Mag.rootMark q4 q32)
     have q82 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) 25 rfl rfl
     have q86 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q51)
     have q87 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) q86
     have q88 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q4 q11 5 _ 25 rfl rfl) (@Tropic.Op.maxX q4 _ _)
     have q89 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q87
     have q97 := fun (q92 : Tropic.Good q4 true true q10) => have q93 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q4 q7 (Tropic.Step.zero q4)) q92 :); have q94 := (Tropic.Lin.ofGood _ _ false q8 false _ _
       (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 25 10)) q94 :);
       (Tropic.Lin.finish q4 q11 false q8 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q4 q11 9 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
          (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))))
          (Tropic.Lin.plus _ _ _ _ _ q40 _ q95) 0 q77 q49 :)
     have q99 := fun (q1 : ¬q2 ≤ std b) => have q28 := (fun (q26 : ¬Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) (@Tropic.Step.sign_cover q4 q5 q26)) :); have q29 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
       (Tropic.spot_intro q4 q11 0 q5 25 rfl rfl) (Classical.byContradiction q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q25 (Tropic.Pack.spot (Nat.pow 25 0)) q29 :); have q38 := (fun
       (q36 : Tropic.Good q4 false false q5) => have q37 := (@Iff.mpr _ (Tropic.Good q4 true true q5) (Tropic.Op.leSub q4 q2 (std b)) (Tropic.Step.of_zero _ _ true q36) :); (q1 q37 :) :); have q53 := (fun (q35 : Tropic.Cmp q4 q32 q5 q9) =>
       Tropic.Step.cmp_link _ _ _ _ q35 q38 (Classical.byContradiction q51) :); have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) q53 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 8))) q54 (Tropic.Pack.spot (Nat.pow 25 10)) q55 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q57 _ q56 :); have q65 := (fun (q63 : Tropic.Good q4 true true q5) => q1
       (@Iff.mpr _ _ (Tropic.Op.leSub q4 q2 (std b)) q63) :); have q67 := (fun (q34 : ¬Tropic.Promo q4 true q5 q6) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 6 q6 25 rfl rfl) q34 :);
       have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q5 _
       (Tropic.Lin.rzPlus _ _ _ q18 _ q21)) _ q61 :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q4 q11 0 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
       (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 10)))))
       (Tropic.Lin.plus _ _ _ _ _ q62 _ q58) 0 (@Tropic.checked q4 q11 _ 25 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q84 := (fun (q31 : Tropic.Cmp q4 q32 q10 q6) =>
       have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 10 q10 25 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q6 25 rfl rfl) q31 q72 (Tropic.Mag.rootMark q4 q32) :); have q81 := (Tropic.Mag.plus _ _ _ _ q69 _
       (Tropic.Mag.plus _ _ _ _ q73 _ q80) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 6 q6 25 rfl rfl) _ _ q33 q48 (Tropic.Step.cmp_link _ q32 _ _ q68 q38) _ q81 q82 :); (Tropic.Mag.finish _ _ q83 :) :);
       have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 6 q6 25 rfl rfl) q84 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q85 _ q89 :);
       have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q22 _ q30) _ q90 :);
       (Tropic.Lin.finish q4 q11 true q10 true (Tropic.Pack.spot (Nat.pow 25 10)) (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
          (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
          (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) q91 0
          (@Tropic.checked q4 q11 _ 25 rfl rfl) q97 :)
     exact Classical.byContradiction q99)
  have eq := u.send_mul g.supp h
  rw [u.send_scalar] at eq
  have i := u.send_ok k.integral
  rw [eq] at m i
  have g1 := Op.integral_scalar_iff.mp g.integral
  have g2 := Op.bdd_scalar_iff.mp (Op.scalar x : u.d.R).bdd_logHouse
  have g3 := (Op.scalar x : u.d.R).logHouse_nonneg
  (suffices q0 : ∀ {x21 : u.d.K}, (¬x21 = 0) → (IsIntegral ℤ x21) → ∀ (capture : Type), ∀ (x25 : DecidableEq capture), (∀ (v : Arch u.d.K), @LE.le ℝ _ (‖DFunLike.coe v x21‖) (@Real.exp (@sInf ℝ _ (@Set.ofPred ℝ (fun (c : ℝ) => @And (0 ≤ c)
     (∀ (x28 : capture), ∀ (j : capture), ∀ (x30 : Gate), ∀ (x31 : Arch u.d.K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch u.d.K) u.d.K (fun x => ℂ) _ x31 (@DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _
     (@MonoidAlgebra.coeff u.d.K Gate _ (@Matrix.diagonal capture (MonoidAlgebra u.d.K Gate) _ _ (fun (x32 : capture) => @MonoidAlgebra.single u.d.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)) x21) x28 j)) x30))) (Real.exp c))))))) → (@LE.le ℝ _ 0 (@sInf ℝ _ (@Set.ofPred ℝ (fun (c : ℝ) => @And (0 ≤ c)
     (∀ (x28 : capture), ∀ (j : capture), ∀ (x30 : Gate), ∀ (v : Arch u.d.K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch u.d.K) u.d.K (fun x => ℂ) _ v (@DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ (@MonoidAlgebra.coeff u.d.K Gate _
     (@Matrix.diagonal capture (MonoidAlgebra u.d.K Gate) _ _ (fun (x32 : capture) => @MonoidAlgebra.single u.d.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)) x21) x28 j)) x30))) (Real.exp c)))))) → ∀ (x28 : Type), ∀ (x29 : Finite
     (x28 × capture)), ∀ (x30 : Gate → x28 ≃ x28), ∀ {x31 : Matrix capture capture (MonoidAlgebra u.d.K Gate)}, (@Integral ((field u.d).K) (x28 × capture) (x28 × capture) ((field u.d).field) (@HMul.hMul (Matrix (x28 × capture)
     (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (x28 × capture) (x28 × capture) (x28 × capture)
     ((field u.d).K) (@Fintype.ofFinite (x28 × capture) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, x28 × capture⟩, x28 × capture⟩, field u.d⟩, x28 × capture⟩, x29⟩)
     (@HSMul.hSMul ((field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@instHSMul ((field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K)
     (@Matrix.smul (x28 × capture) (x28 × capture) ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) x21 (@OfNat.ofNat (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (x28 × capture)
     (x28 × capture) (field u.d).K) (@Matrix.one (x28 × capture) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))))) (Represent.send x30 x31)))) (@Distrib.toMul
     ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@HSMul.hSMul ((field u.d).K) (Matrix
     (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@instHSMul ((field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@Matrix.smul (x28 × capture) (x28 × capture)
     ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) x21 (@OfNat.ofNat (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@Matrix.one
     (x28 × capture) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) (Represent.send x30 x31))) → ∀ (x33 : ℕ), (@LE.le ℝ _ (@sInf ℝ _
     (@Set.ofPred ℝ (fun (c : ℝ) => @And (0 ≤ c) (∀ (x35 : capture), ∀ (j : capture), ∀ (x37 : Gate), ∀ (v : Arch u.d.K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch u.d.K) u.d.K (fun x => ℂ) _ v (@DFunLike.coe (Gate →₀ u.d.K) Gate (fun x =>
     u.d.K) _ (@MonoidAlgebra.coeff u.d.K Gate _ (@Matrix.diagonal capture (MonoidAlgebra u.d.K Gate) _ _ (fun (x39 : capture) => @MonoidAlgebra.single u.d.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)) x21) x35 j)) x37))) (Real.exp c))))) (b * Nat.cast x33)) → (@LE.le ℝ _ (@rowHt ((field u.d).K) (x28 × capture) (x28 × capture) ((field u.d).field) (@HMul.hMul
     (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (x28 × capture)
     (x28 × capture) (x28 × capture) ((field u.d).K) (@Fintype.ofFinite (x28 × capture) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, x28 × capture⟩, x28 × capture⟩, field u.d⟩, x28 × capture⟩, x29⟩)
     (@HSMul.hSMul ((field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@instHSMul ((field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K)
     (@Matrix.smul (x28 × capture) (x28 × capture) ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) x21 (@OfNat.ofNat (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (x28 × capture)
     (x28 × capture) (field u.d).K) (@Matrix.one (x28 × capture) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))))) (Represent.send x30 x31)))) (@Distrib.toMul
     ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@HSMul.hSMul ((field u.d).K) (Matrix
     (x28 × capture) (x28 × capture) (field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@instHSMul ((field u.d).K) (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@Matrix.smul (x28 × capture) (x28 × capture)
     ((field u.d).K) ((field u.d).K) (@instSMulOfMul ((field u.d).K) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) x21 (@OfNat.ofNat (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (x28 × capture) (x28 × capture) (field u.d).K) (@Matrix.one
     (x28 × capture) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) (Represent.send x30 x31))) (b * Nat.cast x33)) → @Clear
     ((field u.d).K) (x28 × capture) (x28 × capture) _ (Represent.send x30 x31) x21 (b * Nat.cast x33) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed u.d.K
      let q12 := GermKit.U.standard Type
      let q13 := u.d.S
      have q18 := @Op.logHouse._proof_1 q13 u.d.K Gate u.d.field (Op.scalar x)
      have q20 := @Op.scalar._proof_1 q13 u.d.K Gate u.d.field Gate.instGroup u.d.idx x
      let q23 := opObj q13 u.d.K Gate
      let q25 := fixed ℝ
      have q40 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx q13 u.d.idx)
      let q41 := (params u).L
      let q59 := Arr (fixed Gate) (HPerm u.h.I)
      let q67 := (params u).k
      let q75 := Transfer.Prog.push PUnit.{1} (fun ρ => u.d.K) q4 Transfer.Prog.empty x
      let q76 := NF.K q67
      have q86 := fun (q77 : ShelfModel.Stage) => have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q67 _ (fun i => field u.d) (@Transfer.Prog.models_empty q77) (@Transfer.tr_std q77 StationField
        (field u.d)) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q81 :); have q84 := (fun (q78 : ShelfModel.Sample → u.d.K) (q79 : Rep q77 x q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        u.d.K) q4 _ x _ q78 (@Transfer.Prog.models_empty q77) q79 :); have q83 := (Transfer.Prog.fits _ (fun ρ => u.d.K) (fun ρ => ρ.2) _ q76 _ q80 q82 :); (Transfer.doneBase q77 _ q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type u.d.K) q84 :)
      have q87 := Transfer.doneClose _ _ q86
      let q88 := Transfer.Prog.read ((_ : PUnit.{1}) × u.d.K) (fun ρ => u.d.K) (fun ρ => ρ.2) q75 q76 q87
      let q89 := Params.scalar (params u) q88
      let q90 := send u A
      have q91 := @NF.instHMulElMatOfHFinite._proof_2 q67 q41 _ q41 q40 q89 q90
      let q98 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q41) q41) q67) q41
      let q104 := NF.mat q67 q41 q41
      let q114 := q89 * q90
      let q127 : (Hy ℝ) := hnatCast u.d.n
      have q218 := fun (q1 : ShelfModel.Stage) => have q216 := (fun (q2 : ShelfModel.Sample → u.d.K) (q3 : Rep q1 x q2) => have q5 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 u.d.K 0) :); have q214 := (fun (q6 : Reidx q1)
        (q7 : ∀ (i : ShelfModel.Sample), ¬q2 (q6.run i) = 0) => have q212 := (fun (q8 : Reidx q6.stage) (q9 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q2 (q6.run (q8.run i)))) => have q210 := (fun (q10 : ShelfModel.Sample → Type)
        (q11 : Rep q8.stage q13 q10) => have q208 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q10 (q14.run i))) (q16 : Rep q14.stage (I := DecEqObj q13) (α := fun (i : ShelfModel.Sample) => DecidableEq (q10
        (q14.run i))) idxDec q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q4 _ x _ (fun i => q2 (q6.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q14) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => q10 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q11 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2)
        (DecEqObj q13) _ idxDec _ q15 q19 q16 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q4 _ x _ (fun i => q2 (q6.run (q8.run (q14.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q14) :);
        have q24 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q13) (Op.scalar x) (fun i =>
        ⟨PUnit.unit, q10 (q14.run i)⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q6.run (q8.run (q14.run i))))) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q25 _ (Op.logHouse (S := q13) (G := Gate) (Op.scalar x)) _ (fun i => sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q10 (q14.run i)) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.diagonal (fun x => MonoidAlgebra.single 1 (q2
                                                                                        (q6.run (q8.run (q14.run i))))) i_1 j).coeff g)‖ ≤ Real.exp c}) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q24) :);
        have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch u.d.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q26 :); have q207 := (fun (q28 : Reidx q14.stage) (q29 : ∀ (i : ShelfModel.Sample) (v : Arch u.d.K), ‖DFunLike.coe v
        (q2 (q6.run (q8.run (q14.run (q28.run i)))))‖ ≤ Real.exp (sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q10 (q14.run (q28.run i))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.diagonal (fun x => MonoidAlgebra.single 1 (q2
                                                                          (q6.run (q8.run (q14.run (q28.run i)))))) i_1 j).coeff g)‖ ≤ Real.exp c})) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage ℝ 0) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => q10 (q14.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage)
        (Rep.reidx (Rep.reidx q11 q14) q28) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q20 _ (@Transfer.Prog.models_push _ _ _ q4 _ x _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q31 (@Rep.reidx _ _ _ _ q15 q16 q28))
        (@Rep.reidx _ q4 _ x _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q14) q28)) :); have q33 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q23
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q13) (Op.scalar x) (fun i => ⟨PUnit.unit, q10 (q14.run (q28.run i))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q6.run (q8.run (q14.run
        (q28.run i)))))) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (Op.logHouse (S := q13) (G := Gate) (Op.scalar x)) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q10 (q14.run (q28.run i))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.diagonal (fun x => MonoidAlgebra.single 1 (q2 (q6.run (q8.run (q14.run
                (q28.run i)))))) i_1 j).coeff g)‖ ≤ Real.exp c}) q30 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q33) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q206 := (fun (q36 : Reidx q28.stage)
        (q37 : ∀ (i : ShelfModel.Sample), 0 ≤ sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q10 (q14.run (q28.run (q36.run i)))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.diagonal (fun x => MonoidAlgebra.single 1 (q2 (q6.run (q8.run
                                                      (q14.run (q28.run (q36.run i))))))) i_1 j).coeff g)‖ ≤ Real.exp c}) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q14) q28) q36 :); have q204 := (fun
        (q38 : ShelfModel.Sample → Type) (q39 : Rep q36.stage u.h.I q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ q38 (@Transfer.Prog.models_empty q36.stage) q39 :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => Type) q12 _ q13 _ (fun i => q10 (q14.run (q28.run (q36.run i)))) q42 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _
        (fun i => q38 i × q10 (q14.run (q28.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q46 :); have q202 := (fun (q48 : Reidx q36.stage)
        (q49 : ∀ (i : ShelfModel.Sample), Finite (q38 (q48.run i) × q10 (q14.run (q28.run (q36.run (q48.run i)))))) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ (fixed Gate) _ (fun i => Gate)
        (@Transfer.Prog.models_empty q48.stage) (@Transfer.tr_std q48.stage Type Gate) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run i)) (@Transfer.Prog.models_empty q48.stage)
        (Rep.reidx q39 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run i)) q51 (Rep.reidx q39 q48) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ (HPerm u.h.I) _ (fun i => q38 (q48.run i) ≃ q38 (q48.run i)) q50 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q201 := (fun
        (q56 : Reidx q48.stage) (q57 : (i : ShelfModel.Sample) → Gate → q38 (q48.run (q56.run i)) ≃ q38 (q48.run (q56.run i))) (q58 : Rep q56.stage u.h.move q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _
        (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ q43 q48) q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q13 _ (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run i)))))) q60 (Rep.reidx (Rep.reidx q43 q48) q56) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q61 :); have q100 := (Rep.reidx (@Rep.reidx _ q4 _ x _ (@Rep.reidx _ q4 _ x _ (@Rep.reidx _ q4 _ x _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q14) q28) q36) q48) q56 :); have q121 := (Rep.reidx
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q28) q36) q48) q56 :); have q200 := (fun (q63 : Reidx q56.stage) (q64 : (i : ShelfModel.Sample) → Matrix (q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run i))))))) (q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))) (MonoidAlgebra u.d.K Gate)) (q65 : Rep q63.stage A q64) => have q66 := (@Transfer.tr_std q63.stage StationField (field u.d) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q67 _ (fun i => field u.d) (@Transfer.Prog.models_empty q63.stage) q66 :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q48) q56) q63 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run (q56.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q13 _ (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))) q70 (@Rep.reidx _ q12 _ _ _ (Rep.reidx (Rep.reidx q43 q48) q56) q63) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))) q68 q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))) q73 q72 :); have q93 := (fun
        (q92 : ShelfModel.Sample) => q49 (q56.run (q63.run q92)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run i))))))) (@Transfer.Prog.models_empty q63.stage) q72 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run i))))))) q94 q72 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q67 _ (fun i => field u.d) q95 q66 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _
        (fun i => q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))) q96 q72 :); have q99 := (@Transfer.Prog.models_assumeProof q63.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ q98 q40 (fun i => ⟨⟨⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run i))))))⟩, q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))⟩, field u.d⟩, q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run i))))))⟩) q93 q97 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q4 _ x _ (fun i => q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))))) (@Transfer.Prog.models_empty q63.stage)
        (Rep.reidx q100 q63) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q76 _ q88 _ (fun i => q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))))) q74
        (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q101) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q67 q41) _ (@Transfer.Prog.models_push _ _ _ _ _ q67 _ _ q94 q66) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q104 _ 1 _ (fun (x116 : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run x116))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run x116))))))) (q38 (q48.run (q56.run (q63.run x116))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x116))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run
        (q63.run x116))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x116))))))) (q38 (q48.run (q56.run (q63.run x116))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x116))))))) (field u.d).K) (@Matrix.one
        (q38 (q48.run (q56.run (q63.run x116))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x116))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q102 q103 :);
        have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q67 q41 q41 q88 1) _ q105 :); have q107 := (@Transfer.Prog.models_push q63.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q104 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q41) q98 q40) q89 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run
        (q56.run (q63.run i))))))⟩, q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i))))))⟩, field u.d⟩, q38 (q48.run (q56.run (q63.run i))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run i))))))⟩, q49 (q56.run (q63.run i))⟩) (fun (x118 : ShelfModel.Sample) => @HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118)))))))
        (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run x118))))))) (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run x118))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118))))))) (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run x118))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118))))))) (q38 (q48.run (q56.run
        (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run x118))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x118)))))))
        ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q99 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.d.S _ (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run i)))))))
        (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q12 _ _ _ (Rep.reidx (Rep.reidx q43 q48) q56) q63) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run (q56.run
        (q63.run i)))) q108 q69 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q59 _ u.h.move _ (fun i => q57 (q63.run i)) q109 (Rep.reidx q58 q63) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 _ A _ q64 q110 q65 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u A) _ q111 :); have q113 := (@Transfer.Prog.models_push q63.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q104
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q104 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q41) q98 q40) q89) q90 (fun (x124 : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))⟩, q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run
        (q36.run (q48.run (q56.run (q63.run x124))))))⟩, field u.d⟩, q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))⟩, q49 (q56.run (q63.run x124))⟩) (@HSMul.hSMul
        ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))) (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run x124))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))) (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run x124))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run
        (q36.run (q48.run (q56.run (q63.run x124))))))) (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run
        (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))) (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))) (field u.d).K) (@Matrix.one
        (q38 (q48.run (q56.run (q63.run x124))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x124))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _))))) (fun i => Represent.send (q57 (q63.run i))
        (q64 i)) q107 q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q104 _ q114 _ (fun (x126 : ShelfModel.Sample) => @HMul.hMul (Matrix (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run
        (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (field u.d).K) (Matrix (q38
        (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126)))))))
        (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) ((field u.d).K) (Fintype.ofFinite (q38 (q48.run (q56.run
        (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126)))))))) _ _) (@HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run x126))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run x126))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (q38 (q48.run (q56.run
        (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run x126))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run x126)))))))
        ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (Represent.send (q57 (q63.run x126)) (q64 x126))) q74 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q113) :); have q116 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Integral ρ.2) _ _ q115 :); have q199 := (fun (q117 : Reidx q63.stage) (q118 : ∀ (x129 : ShelfModel.Sample), @Integral ((field u.d).K) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run
        (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) _ (@HMul.hMul (Matrix (q38 (q48.run (q56.run (q63.run
        (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run
        (q117.run x129)))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run
        (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q38
        (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) ((field u.d).K) (Fintype.ofFinite (q38 (q48.run (q56.run (q63.run
        (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129))))))))) _ _) (@HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run
        (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run
        (q117.run x129)))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (field u.d).K) (nat_lit 1)
        (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run
        (q36.run (q48.run (q56.run (q63.run (q117.run x129)))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run (q117.run x129)))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run x129))))))))
        ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (Represent.send (q57 (q63.run (q117.run x129))) (q64 (q117.run x129))))) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => q10
        (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run i)))))))) (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx (Rep.reidx q43 q48) q56) q63) q117) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q13) _ idxDec _ (fun i => q15 (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run i))))))) q122 (Rep.reidx (Rep.reidx q121 q63) q117) :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q4 _ x _ (fun i => q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run i)))))))))) q123 (@Rep.reidx _ q4 _ x _ (Rep.reidx q100 q63) q117) :);
        have q125 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q13) (Op.scalar x) (fun i =>
        ⟨PUnit.unit, q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run i)))))))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run
        (q117.run i))))))))))) q122 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q124) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (Op.logHouse (S := q13) (G := Gate) (Op.scalar x)) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run i)))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.diagonal (fun x => MonoidAlgebra.single 1 (q2 (q6.run
                (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run i))))))))))) i_1 j).coeff g)‖ ≤ Real.exp c}) (@Transfer.Prog.models_empty q117.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q125) :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (std b) _ (fun i => b) (@Transfer.Prog.models_empty q117.stage) (@Transfer.tr_std q117.stage ℝ b) :); have q197 := (fun (q119 : ShelfModel.Sample → ℕ)
        (q120 : Rep q117.stage u.d.n q119) => have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ u.d.n _ q119 (@Transfer.Prog.models_empty q117.stage) q120 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast u.d.n) _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ q127 _ (fun i => Nat.cast (q119 i)) q128 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul (std b) q127) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (std b * q127) _ (fun i => b * Nat.cast (q119 i)) q126 q132 :); have q134 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q133 :); have q196 := (fun (q135 : Reidx q117.stage)
        (q136 : ∀ (i : ShelfModel.Sample), sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))) (g : Gate) (v : Arch u.d.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.diagonal
                                                   (fun x => MonoidAlgebra.single 1 (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i)))))))))))) i_1 j).coeff g)‖ ≤ Real.exp c} ≤ b * Nat.cast
        (q119 (q135.run i))) => have q137 := (@Transfer.tr_std q135.stage StationField (field u.d) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q67 _ (fun i => field u.d)
        (@Transfer.Prog.models_empty q135.stage) q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i)))))) (@Transfer.Prog.models_empty q135.stage)
        (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ q69 q117) q135) :); have q140 := (Rep.reidx (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx (Rep.reidx q43 q48) q56) q63) q117) q135 :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))) q139 q140 :); have q142 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run i))))))))) q138 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))) q143 q142 :); have q147 := (fun (q145 : ShelfModel.Sample) => q49 (q56.run (q63.run (q117.run (q135.run q145)))) :); have q148 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))) (@Transfer.Prog.models_empty q135.stage) q142 :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run i))))))))) q148 q142 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q67 _ (fun i => field u.d) q149 q137 :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q41 _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))) q150 q142 :);
        have q152 := (@Transfer.Prog.models_assumeProof q135.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ q98 q40 (fun i => ⟨⟨⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run
        (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))⟩, q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run i))))))))⟩, field u.d⟩, q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))⟩) q147 q151 :);
        have q153 := (Transfer.Prog.rep_read _ _ _ _ _ q87 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ x _ _ (@Transfer.Prog.models_empty q135.stage) (@Rep.reidx _ q4 _ x _ (@Rep.reidx _ q4 _ x _ (Rep.reidx q100 q63) q117) q135)) :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) q76 _ q88 _ (fun i => q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))))) q144 q153 :);
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) q104 _ 1 _ (fun (x164 : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x164))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x164))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x164))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run x164))))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x164))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x164)))))))))
        (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x164))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x164))))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run (q117.run
        (q135.run x164))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x164))))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q154 (@Transfer.Prog.rep_read _ _ _ _ _ q104
        (NF.instOneElMat._proof_1 q67 q41) _ (@Transfer.Prog.models_push _ _ _ _ _ q67 _ _ q148 q137)) :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instSMulElKMat._proof_1 q67 q41 q41 q88 1) _ q155 :);
        have q157 := (@Transfer.Prog.models_push q135.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q104 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q41) q98 q40) q89 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))⟩, q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run i))))))))⟩, field u.d⟩, q38 (q48.run (q56.run (q63.run (q117.run (q135.run i))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))⟩, q49 (q56.run (q63.run (q117.run
        (q135.run i))))⟩) (fun (x166 : ShelfModel.Sample) => @HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run x166))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run
        (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run
        (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run
        (q117.run (q135.run x166))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) (field u.d).K) (@Matrix.one (q38 (q48.run
        (q56.run (q63.run (q117.run (q135.run x166))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x166))))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q152 q156 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.d.S _ (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run i))))))))) (@Transfer.Prog.models_empty q135.stage) q140 :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run i)))))) q158 (Rep.reidx (Rep.reidx q69 q117) q135) :); have q160 := (Rep.reidx
        (@Rep.reidx _ q59 _ _ _ (Rep.reidx q58 q63) q117) q135 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q59 _ u.h.move _ (fun i => q57 (q63.run (q117.run (q135.run i)))) q159 q160 :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 _ A _ (fun i => q64 (q117.run (q135.run i))) q161 (@Rep.reidx _ q23 _ A _ (@Rep.reidx _ q23 _ A q64 q65 q117) q135) :);
        have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u A) _ q162 :); have q164 := (@Transfer.Prog.models_push q135.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q104
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q104 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q41) q98 q40) q89) q90 (fun (x173 : ShelfModel.Sample) => @Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))⟩, q38 (q48.run
        (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))⟩, field u.d⟩, q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))⟩, q49 (q56.run (q63.run (q117.run (q135.run x173))))⟩) (@HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run
        (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run x173))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))) (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run x173))))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))) (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run
        (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x173))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run
        (q56.run (q63.run (q117.run (q135.run x173))))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x173))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run x173))))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _))))) (fun i => Represent.send (q57 (q63.run (q117.run (q135.run i)))) (q64 (q117.run (q135.run i)))) q157 q163 :);
        have q165 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q104 _ q114 _ (fun (x174 : ShelfModel.Sample) => @HMul.hMul (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run x174))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run
        (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run x174))))))))) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run
        (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) ((field u.d).K) (Fintype.ofFinite (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174)))))))))) _ _) (@HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run
        (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (field u.d).K) (Matrix
        (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))))) (@OfNat.ofNat (Matrix (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run
        (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run
        (q56.run (q63.run (q117.run (q135.run x174))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) (field u.d).K)
        (@Matrix.one (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x174))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x174))))))))) ((field u.d).K) (fun a b => Classical.propDecidable
        (a = b)) _ _)))) (Represent.send (q57 (q63.run (q117.run (q135.run x174)))) (q64 (q117.run (q135.run x174))))) q144 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q164) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.ht._proof_1 q67 q41 q41 q114) _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (NF.ht q114) _ (fun (x176 : ShelfModel.Sample) => @rowHt ((field u.d).K) (q38 (q48.run (q56.run (q63.run (q117.run
        (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run x176))))))))) _ (@HMul.hMul (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run
        (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q38 (q48.run
        (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run
        (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176)))))))))
        ((field u.d).K) (Fintype.ofFinite (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176)))))))))) _ _) (@HSMul.hSMul ((field u.d).K)
        (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10
        (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run
        (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) _ (q2 (q6.run (q8.run
        (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run
        (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) (nat_lit 1)
        (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (q38 (q48.run (q56.run (q63.run (q117.run
        (q135.run x176))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run (q117.run (q135.run x176))))) × q10 (q14.run (q28.run
        (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run x176))))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (Represent.send (q57 (q63.run (q117.run (q135.run x176)))) (q64 (q117.run
        (q135.run x176)))))) (@Transfer.Prog.models_empty q135.stage) q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (std b) _ (fun i => b) (@Transfer.Prog.models_empty q135.stage)
        (@Transfer.tr_std q135.stage ℝ b) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ q127 _ (fun i => Nat.cast (q119 (q135.run i))) q168 (@Transfer.Prog.rep_read _ _ _ _ _ q25
        (@hnatCast._proof_1 ℝ Real.instNatCast u.d.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q135.stage) (@Rep.reidx _ _ _ _ q119 q120 q135))) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul (std b) q127) _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (std b * q127) _ (fun i => b * Nat.cast (q119 (q135.run i))) q167 q170 :);
        have q172 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q171 :); have q195 := (fun (q173 : Reidx q135.stage) (q174 : ∀ (x183 : ShelfModel.Sample), @LE.le ℝ _ (@rowHt ((field u.d).K) (q38 (q48.run (q56.run (q63.run
        (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10
        (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) _ (@HMul.hMul (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run
        (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10
        (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q38 (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run
        (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))))))) ((field u.d).K) (Fintype.ofFinite (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183))))))))))) _ _) (@HSMul.hSMul ((field u.d).K) (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (field u.d).K) (Matrix (q38
        (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (field u.d).K) _ (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run
        (q135.run (q173.run x183)))))))))))) (@OfNat.ofNat (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (field u.d).K) (nat_lit 1)
        (@One.toOfNat1 (Matrix (q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (q38 (q48.run (q56.run (q63.run
        (q117.run (q135.run (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) (field u.d).K) (@Matrix.one (q38 (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run x183)))))) × q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run x183)))))))))) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (Represent.send (q57 (q63.run
        (q117.run (q135.run (q173.run x183))))) (q64 (q117.run (q135.run (q173.run x183))))))) (b * Nat.cast (q119 (q135.run (q173.run x183))))) => have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.d.S _ (fun i => q10
        (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run i)))))))))) (@Transfer.Prog.models_empty q173.stage) (@Rep.reidx _ q12 _ _ _ q140 q173) :); have q176 := (Rep.reidx (Rep.reidx
        (Rep.reidx q69 q117) q135) q173 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run i))))))) q175 q176 :);
        have q178 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.2 ≃ ρ.2) q59 _ u.h.move _ (fun i => q57 (q63.run (q117.run (q135.run (q173.run i))))) q177 (Rep.reidx q160 q173) :); have q179 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra u.d.K Gate)) q23 _ A _ (fun i => q64 (q117.run (q135.run (q173.run i)))) q178 (@Rep.reidx _ q23 _ A _ (@Rep.reidx _ q23 _ A _ (@Rep.reidx _ q23 _ A q64 q65 q117) q135) q173) :);
        have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (send._proof_1 u A) _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.h.I _ (fun i => q38 (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run i)))))))
        (@Transfer.Prog.models_empty q173.stage) q176 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ u.d.S _ (fun i => q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run i)))))))))) q181 (Rep.reidx q140 q173) :); have q183 := (@Transfer.Prog.models_push q173.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) (Params.mat (params u))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty u.h.I) q13) q90 (fun i => ⟨⟨PUnit.unit, q38 (q48.run (q56.run (q63.run (q117.run (q135.run
        (q173.run i))))))⟩, q10 (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run i)))))))))⟩) (fun i => Represent.send (q57 (q63.run (q117.run (q135.run (q173.run i))))) (q64 (q117.run (q135.run
        (q173.run i))))) q182 q180 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => u.d.K) q4 _ x _ (fun i => q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run (q63.run (q117.run (q135.run (q173.run i)))))))))))) q183
        (@Rep.reidx _ q4 _ x _ (@Rep.reidx _ q4 _ x _ (@Rep.reidx _ q4 _ x _ (Rep.reidx q100 q63) q117) q135) q173) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ u.d.n _ (fun i => q119 (q135.run (q173.run i))) q184
        (Rep.reidx (Rep.reidx q120 q135) q173) :); have q186 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 (b * Nat.cast ρ.2)) _ _ q185 :);
        have q193 : (∀ (q187 : ShelfModel.Sample), Clear (Represent.send (q57 (q63.run (q117.run (q135.run (q173.run q187))))) (q64 (q117.run (q135.run (q173.run q187))))) (q2 (q6.run (q8.run (q14.run (q28.run (q36.run (q48.run (q56.run
          (q63.run (q117.run (q135.run (q173.run q187)))))))))))) (b * Nat.cast (q119 (q135.run (q173.run q187))))) := (fun (q187 : ShelfModel.Sample) => let q188 := (q56.run (q63.run (q117.run (q135.run (q173.run q187)))) :);
        let q189 := (q48.run q188 :); let q190 := (q36.run q189 :); let q191 := (q14.run (q28.run q190) :); (q0 (q7 (q8.run q191)) (q9 q191) _ _ (q29 q190) (q37 q189) _ (q49 q188) _ (q118 (q135.run (q173.run q187))) _ (q136 (q173.run q187))
        (q174 q187) :) :); (Transfer.doneBase q173.stage _ (Transfer.finish (Clears u x q90 b) _ q186 q193) :) :); (Transfer.dischargeProof _ _ _ m _ q172 q195 :) :); (Transfer.dischargeProof _ _ _ l _ q134 q196 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117.stage Type ℕ) q197 :) :); (Transfer.dischargeProof _ _ _ i _ q116 q199 :) :); (Transfer.discharge _ _ q23 _ _ q62 q200 :) :); (Transfer.discharge _ _ q59 _ _ q55 q201 :) :);
        (Transfer.dischargeProof _ _ _ (id q40) _ (Transfer.tr_fact (IsHFinite q41) _ q47) q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage (Type 1) Type) q204 :) :);
        (Transfer.dischargeProof _ _ _ g3 _ q35 q206 :) :); (Transfer.dischargeProof _ _ _ g2 _ q27 q207 :) :); (Transfer.discharge _ _ (DecEqObj q13) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q12 _ q13 _ q10 (@Transfer.Prog.models_empty _) q11)) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q210 :) :); (Transfer.dischargeProof _ _ _ g1 _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ x _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ x q2 q3 q6))) q212 :) :); (Transfer.dischargeProof _ _ _ hx _
        (Transfer.tr_not _ _ q5) q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type u.d.K) q216 :)
      exact Transfer.doneClose _ _ q218); clear A h x hx g k bg bk l m eq i g1 g2 g3; intro x hx g1 capture capture g2 g3 capture capture capture A i capture l m)
  simp only [Matrix.smul_mul, Matrix.one_mul] at i m

  exact ⟨hx,g1,i,(house_le.mpr ⟨g3,g2⟩).trans l,m⟩

end OAI.NumberTheory.ShaFiniteness.Init.Setup
