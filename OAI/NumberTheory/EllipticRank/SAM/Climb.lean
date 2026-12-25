-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Tower

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Zig
open scoped Clock
variable {U J : NSA.Obj.{0}} {k h : ℕˢ}
variable {c : Net U J} {g : U ⟶ᵢ Ticket k J}

abbrev Book (U J : NSA.Obj.{0}) (k h : ℕˢ) := Deck (h*(k+1)) (Dice U J k h)
abbrev Gates (a : Clock G) (c : Net U J) (g : U ⟶ᵢ Ticket k J)
    (X : State U → V.Flag) (Y : Book U J k h → State U → V.Flag) :=
  DAG a (priority U k h) (link c g h (std false)) (link c g h (std true)) X Y

variable {a : Clock G} {X : State U → V.Flag} {Y : Book U J k h → State U → V.Flag}

private theorem index {i : ℕˢ} (ih : i < h) :
    (h-(i+1))*(k+1)+k+1 = (h-i)*(k+1) ∧
    (h-(i+1))*(k+1)+k < h*(k+1) := by
  (suffices q0 : ∀ {i h : ℕ}, i < h → ∀ {k : ℕ}, (h - (i + 1)) * (k + 1) + k + 1 = (h - i) * (k + 1) ∧ (h - (i + 1)) * (k + 1) + k < h * (k + 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := h - (i + 1)
      let q14 := k + 1
      let q15 := q13 * q14
      let q16 := q15 + k
      have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q51 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 h q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q50 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => q4 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q18 (@Transfer.tr_std q9.stage ℕ 1) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q2 (q9.run i) + 1) q17 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h (i + 1)) _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q4 (q9.run i) - (q2 (q9.run i) + 1)) (@Transfer.Prog.models_empty q9.stage) q22 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) q17 (Rep.reidx q3 q9) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h i) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (h - i) _ (fun i => q4 (q9.run i) - q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q36 :); have q48 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage k q11) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q9.stage ℕ 1) :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q11 i + 1) q23 q26 :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q13 q14) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => (q4 (q9.run i) - (q2
        (q9.run i) + 1)) * (q11 i + 1)) (@Transfer.Prog.models_empty q9.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q11 q29 q12 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q15 k) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => (q4 (q9.run i) - (q2 (q9.run i) + 1)) * (q11 i + 1) + q11 i)
        (@Transfer.Prog.models_empty q9.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q32 (@Transfer.tr_std q9.stage ℕ 1) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q11 i + 1) q37 q26 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat (h - i) q14) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q11 i + 1) q17 q26 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat h q14) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (h * q14) _ (fun i => q4 (q9.run i) * (q11 i + 1)) q32 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q42 :); have q44 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q34 q39) q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => @q0 _ _ (q10 q45) (q11 q45) :); (Transfer.doneBase q9.stage _
        (Transfer.finish _ _ q44 q46) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q48 :) :); (Transfer.dischargeProof _ _ _ ih _ q8 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :)
      exact Transfer.doneClose _ _ q55); clear k h index i ih; intro i h ih k)
  have r : h-(i+1)+1=h-i := by omega
  have s : (h-i)*(k+1) ≤ h*(k+1) := by gcongr; omega
  rw [←r,add_mul] at s ⊢
  omega

theorem block [HFinite U] (q : Gates a c g X Y) {i} (ih : i < h) :
    Block (net c g i) c k
      (fun t x w => Y x (slot i t w))
      (fun x w => Y x (cell i 0 w)) := by
  have lY : Legal Y := q.lic
  obtain ⟨e,b⟩ := index (k:=k) ih
  refine ⟨by unfold slot; exact fun I => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a_1 => plot_fun fun J_3 r_1 x_2 a_2 => Plot.app (Plot.app (lY J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3)
               (plot_id J_3)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩)
               (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push
               ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (i + 1)) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3)
               (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
               ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tile U (Window U i)) (Window U (i + 1)))
               (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U (Window U i))) (Window U (i + 1)))
               (tile U i)) J_3) a_2)))), by exact fun I => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a_1 => Plot.app (Plot.app (lY J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))
                                              (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩)
                                              (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ)
                                              (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                              (GermKit.U.standard Type) Transfer.Prog.empty U) i) 0) J_2) a_1)), fun _ _ _ => q.within .., ?_, ?_⟩
  · intro t tk
    refine ⟨(h-(i+1))*(k+1)+t,key,key_balanced,?_⟩
    have b' := lt_trans (add_lt_add_right tk _) b
    intro x d; constructor
    · funext w; apply q.fresh _ _ _ _ b'
      unfold slot; rw [priority_cell]
      (suffices qqq0 : ∀ {h i k : ℕ} (t : ℕ), (h - (i + 1)) * (k + 1) + 0 ≤ (h - (i + 1)) * (k + 1) + t from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq10 := h - (i + 1)
          let qq11 := qq10 * (k + 1)
          have qq43 := fun (qq1 : ShelfModel.Stage) => have qq41 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 h qq2) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2
            (@Transfer.Prog.models_empty qq1) qq3 :); have qq39 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 i qq4) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ qq4
            (@Transfer.Prog.models_empty qq1) qq5 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq13 (@Transfer.tr_std qq1 ℕ 1) :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat i 1) _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => qq4 i + 1) qq12 qq15 :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instSubHy._proof_1 ℕ instSubNat h (i + 1)) _ qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq10 _ (fun i => qq2 i - (qq4 i + 1)) (@Transfer.Prog.models_empty qq1) qq17 :); have qq37 := (fun
            (qq6 : ShelfModel.Sample → ℕ) (qq7 : Rep qq1 k qq6) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ qq6 (@Transfer.Prog.models_empty qq1) qq7 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ 1 _ (fun i => 1) qq19 (@Transfer.tr_std qq1 ℕ 1) :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (k + 1) _ (fun i => qq6 i + 1) qq18 qq21 :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat qq10 (k + 1)) _ qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _
            (fun i => (qq2 i - (qq4 i + 1)) * (qq6 i + 1)) (@Transfer.Prog.models_empty qq1) qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq24 (@Transfer.tr_std qq1 ℕ 0) :);
            have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq11 0) _ qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq11 + 0) _ (fun i =>
            (qq2 i - (qq4 i + 1)) * (qq6 i + 1) + 0) (@Transfer.Prog.models_empty qq1) qq26 :); have qq35 := (fun (qq8 : ShelfModel.Sample → ℕ) (qq9 : Rep qq1 t qq8) => have qq28 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat qq11 t) _ (@Transfer.Prog.models_push qq1 _ _ _ _ t _ qq8 qq24 qq9) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq11 + t) _ (fun i =>
            (qq2 i - (qq4 i + 1)) * (qq6 i + 1) + qq8 i) qq27 qq28 :); have qq30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq29 :); have qq33 := (fun (qq31 : ShelfModel.Sample) => @qqq0 (qq2 qq31) (qq4 qq31) (qq6 qq31)
            (qq8 qq31) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq30 qq33) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq35 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std qq1 Type ℕ) qq37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq41 :)
          exact Transfer.doneClose _ _ qq43); clear k h g Y block q i ih lY e b t tk b' x d w; intro h i k t); omega
    funext w
    have s := q.step x _ d (slot i (t+1) w) b'
    rw [kick_left,kick_right] at s
    apply s
    all_goals unfold slot; rw [priority_cell]
    rw [add_assoc]
  · refine ⟨(h-(i+1))*(k+1)+k,select i,select_balanced ih.le,?_⟩
    intro x d; funext w
    have s := q.step x _ d (cell i 0 w) b (by rw [priority_cell,e,add_zero])
    rw [pick,pick,mid_self] at s
    apply s
    all_goals
      unfold slot; rw [priority_cell]
      apply add_le_add le_rfl
      generalize ifst _ = z; (suffices qqq0 : ∀ {x29 : ℕ}, ∀ (x30 : Fin x29), @LE.le ℕ Nat.instPreorder.toLE x30.val x29 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have qq21 := fun (qq1 : ShelfModel.Stage) => have qq19 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 k qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ qq2
                                   (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq18 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2
                                   (qq6.run i))) (qq8 : Rep qq6.stage z qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :);
                                   have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ z _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k z) _ qq10 :);
                                   have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ k _ (fun i => qq2 (qq6.run i)) qq12 (Rep.reidx qq3 qq6) :); have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq13 :); have qq16 := (fun (qq15 : ShelfModel.Sample) => @qqq0
                                   (qq2 (qq6.run qq15)) (qq7 qq15) :); (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq14 qq16) :) :); (Transfer.discharge _ _ (HFin k) _ _ qq5 qq18 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq19 :)
                                 exact Transfer.doneClose _ _ qq21); clear k g Y block q lY e b x d s z; intro k z); exact z.isLt.le

variable [Testable U] [Nonempty U] [Testable J] [Nonempty J]
variable [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (Trail k (Key J))]

omit [Testable J] in
theorem price_tile (bal : Balanced g) (i : ℕˢ)
    [Testable (Window U i)] [Testable (Window U (i+1))]
    (F : Window U (i+1) → V.Flag) (l : Legal F) :
    price (net c g (i+1)) F =
      price (stroll k (move (net c g i) c)) (fun w => F (tile U i w)) := by
  unfold price; rw [variance_equiv (l := by exact fun I => l I) (tile U i) F]
  congr 2
  unfold edge; symm; rw [←bal.reindex (hf := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tile U (Window U i)) J_1)) (plot_proof fun i_1 => testable_prod U
                                                  (ProdObj (Window U i) (Window U i)))) (plot_proof fun i_1 => instHFiniteOfTestable)) (plot_proof fun i_1 => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a_1 => Plot.app
    (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tile U
    (Window U i)) (Window U (i + 1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U (Window U i)))
    (Window U (i + 1))) (tile U i)) J_2) a_1)))) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tile U (Window U i)) (Window U (i + 1)))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U (Window U i))) (Window U (i + 1)))
    (tile U i)) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U (Window U i))) (Tile U (Window U i))) J_2) (Plot.app (legal_ieval_const (stroll k (move
    (net c g i) c)) J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) a_1)))))))) _]
  congr; funext u; symm; rw [←ravg_equiv (hf := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (l J_1) a)) (Plot.app (l J_1)
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ =>
    ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Window U (i + 1)) (Window U (i + 1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Window U (i + 1))) (Window U (i + 1))) (ieval (net c g (i + 1)) u)) J_1) a))))) (tile U i) _]
  simp only [net_step]

variable [Testable (Window U h)] [Testable (Book U J k h)]

/-- Mean defect at one level in the DAG execution. -/
def alarm (c : Net U J) (g : U ⟶ᵢ Ticket k J)
    (Y : Book U J k h → State U → V.Flag)
    (i : ℕˢ) [Testable (Window U i)] :=
  ravg fun x => price (net c g i) (fun w => Y x (cell i 0 w))

theorem decline (bal : Balanced g) (q : Gates a c g X Y) (ex : Expands a.d V c)
    (large : 32000000 ≤ G.res k)
    {i} (ih : i < h) [Testable (Window U i)] [Testable (Window U (i+1))] :
    (1/48) * alarm c g Y (i+1) ≤ₐ[a.d] alarm c g Y i := by
  have ly : Legal Y := q.lic
  have eq x := price_tile (c:=c) bal i (fun w => Y x (cell (i+1) 0 w)) (by exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (ly J_1) (legal_auto x J_1)) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ => (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)
    (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (i + 1)) 0) J_1) a)))
  unfold alarm; simp_rw [eq]
  have bd := block_discount ex large (block q ih)
  exact bd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Defect bound by telescope, using triviality at bottom singleton
and logarithmic height (so step costs amplify by at most polynomial). -/
theorem silent (bal : Balanced g) (q : Gates a c g X Y) (ex : Expands a.d V c)
    (large : 32000000 ≤ G.res k)
    (small : (h : ℝˢ) ≼ a.L)
    (test : ∀ i ≤ h, Testable (Window U i)) :
    alarm c g Y h ≤ₐ[a.d] 0 := by
  have ly : Legal Y := q.lic
  have sub t : h-t ≤ h := by (suffices qqq0 : ∀ {h : ℕ} (t : ℕ), h - t ≤ h from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have qq19 := fun (qq1 : ShelfModel.Stage) => have qq17 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 h qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2
                                   (@Transfer.Prog.models_empty qq1) qq3 :); have qq15 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 t qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ qq4 qq6 qq5 :);
                                   have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h t) _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (h - t) _ (fun i => qq2 i - qq4 i)
                                   (@Transfer.Prog.models_empty qq1) qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2 qq9 qq3 :); have qq11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                   ρ.1.2 ≤ ρ.2) _ _ qq10 :); have qq13 := (fun (qq12 : ShelfModel.Sample) => @qqq0 (qq2 qq12) (qq4 qq12) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq11 qq13) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std qq1 Type ℕ) qq15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq17 :)
                                 exact Transfer.doneClose _ _ qq19); rename_i qqc1 qqc0; clear h Y qqc1 qqc0 silent q small test ly t; intro h t); omega
  let : ∀ t, Testable (Window U (h-t)) := fun t => test _ (sub t)
  let f t := alarm c g Y (h-t)
  have lf : Legal f := by unfold f alarm; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qqi1 qqi2 qqi3 qqi4 _ qqi5 _ _ qqi6
                                           let qq6 := internalSpace Dyn
                                           let qq7 := Book U J k h
                                           have qq13 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                           have qq14 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qqi3) qq13
                                           have qq15 := @instHFiniteWindow _ (@instHFiniteOfTestable _ qqi1) h
                                           have qq16 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qqi1) qq15
                                           have qq17 := @instHFiniteProdObj _ _ qq14 (@instHFiniteProdObj _ _ (instHFiniteHFin k) qq16)
                                           have qq18 := @instHFiniteArr _ _ (instHFiniteHFin (h * (k + 1))) qq17
                                           have qq22 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
                                           have qq23 := @instNonemptyElProdObj _ _ qqi4 (@instNonemptyElProdObj _ _ qq22 qq22)
                                           have qq24 := @instNonemptyElProdObj _ _ qqi2 (@instNonemptyElWindow _ qqi2 h)
                                           have qq25 := @instNonemptyElProdObj _ _ qq23 (@instNonemptyElProdObj _ _ qqi5 qq24)
                                           have qq33 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                           let qq34 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U
                                           have qq38 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                           let qq62 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2
                                           let qq63 := fun (ρ : Sigma qq62) => ρ.1.1.1.2 → Fin ρ.1.2 × (Fin ρ.1.2 → (ρ.1.1.2 × Bool × Bool) × Bool)
                                           have qq89 := @instNonemptyElWindow _ qqi2
                                           have qq92 := @instNonemptyElArr (HFin (h * (k + 1))) _ qq25
                                           exact fun (qq1 : Probe) => have qq91 := (fun (qq2 : Probe) (qq3 : NSA.Obj.El (Arr qq2.obj qq1.obj)) (qq4 : NSA.Obj.El qq2.obj → NSA.Obj.El (fixed ℕ)) (qq5 : Plot qq4) =>
                                             have qq8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) qq7 qq2 :); have qq10 := (plot_proof (fun (qq9 : NSA.Obj.El qq2.obj) => qqi6) :);
                                             have qq11 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G qq2) qq8) (fun (qq9 : NSA.Obj.El qq2.obj) => qqi6) qq10 :); have qq19 := (plot_proof (fun (qq12 : NSA.Obj.El qq2.obj) => qq18) :);
                                             have qq20 := (@Plot.app _ _ _ _ _ _ _ _ qq11 (fun (qq12 : NSA.Obj.El qq2.obj) => qq18) qq19 :); have qq26 := (fun (qq21 : NSA.Obj.El qq2.obj) => @instNonemptyElArr (HFin (h * (k + 1))) _ qq25 :);
                                             have qq27 := (@Plot.app _ _ _ _ _ _ _ _ qq20 qq26 (plot_proof qq26) :); have qq88 := (fun (qq28 : Probe) (qq29 : NSA.Obj.El (Arr qq28.obj qq2.obj)) (qq30 : NSA.Obj.El qq28.obj → NSA.Obj.El qq7)
                                             (qq31 : Plot qq30) => have qq32 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V qq28 :); have qq37 := (fun (qq35 : NSA.Obj.El qq28.obj) => @instSubHy._proof_1 ℕ instSubNat h (qq4
                                             (ieval qq29 qq35)) :); have qq39 := (@legal_auto _ _ _ qq38 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty h) qq28 :); have qq40 := (Plot.app
                                             (@legal_ieval_const qq28.obj qq2.obj qq29 qq28) (plot_id qq28) :); have qq41 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq39 (Plot.app (Plot.asLegal qq5 qq28) qq40) :);
                                             have qq42 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ qq33 qq34 qq28) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq37 qq41) :); have qq43 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                             Std.Window ρ.1.2 ρ.2) qq42 :); have qq44 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_price G kx C qq28) qq32) (fun i => Window U (h - qq4 (ieval qq29 i))) qq43 :);
                                             have qq45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U qq28 :); have qq47 := (fun (qq46 : NSA.Obj.El qq28.obj) => this (qq4 (ieval qq29 qq46)) :);
                                             have qq48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app qq44 qq45) qq47 (@plot_proof qq28 _ qq47) :); have qq51 := (fun (qq49 : NSA.Obj.El qq28.obj) => @instNonemptyElWindow _ qqi2 (h - qq4
                                             (ieval qq29 qq49)) :); have qq52 := (@Plot.app _ _ _ _ _ _ _ _ qq48 qq51 (@plot_proof qq28 _ qq51) :); have qq54 := (plot_proof (fun (qq53 : NSA.Obj.El qq28.obj) => qqi1) :);
                                             have qq55 := (@Plot.app _ _ _ _ _ _ _ _ qq52 (fun (qq53 : NSA.Obj.El qq28.obj) => qqi1) qq54 :); have qq57 := (plot_proof (fun (qq56 : NSA.Obj.El qq28.obj) => qqi2) :);
                                             have qq58 := (@Plot.app _ _ _ _ _ _ _ _ qq55 (fun (qq56 : NSA.Obj.El qq28.obj) => qqi2) qq57 :); have qq61 := (fun (qq59 : NSA.Obj.El qq28.obj) => @net._proof_1 U J k c g (h - qq4
                                             (ieval qq29 qq59)) :); have qq64 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push (Sigma qq62) qq63 (Arr U (Ticket k J)) (Transfer.Prog.push
                                             ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) qq62 (Net U J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                             (fun ρ => Type) (GermKit.U.standard Type) qq34 J) k) c) g) qq28 :); have qq65 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq64 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq37 qq41) :);
                                             have qq66 := (@Plot.app _ _ _ _ _ _ _ _ qq58 (fun i => net c g (h - qq4 (ieval qq29 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq61 qq65) :); have qq86 := (fun (qq67 : Probe) (qq68 : NSA.Obj.El
                                             (Arr qq67.obj qq28.obj)) (qq69 : (j : NSA.Obj.El qq67.obj) → NSA.Obj.El (Window U (h - qq4 (ieval qq29 (ieval qq68 j))))) (qq70 : Plot qq69) => have qq71 := (Plot.app
                                             (@legal_ieval_const qq67.obj qq28.obj qq68 qq67) (plot_id qq67) :); have qq72 := (Plot.app (ly qq67) (Plot.app (Plot.asLegal qq31 qq67) qq71) :); have qq75 := (fun (qq73 : NSA.Obj.El qq67.obj) =>
                                             @cell._proof_1 U (h - qq4 (ieval qq29 (ieval qq68 qq73))) 0 (qq69 qq73) :); have qq78 := (fun (qq76 : NSA.Obj.El qq67.obj) => @instSubHy._proof_1 ℕ instSubNat h (qq4 (ieval qq29
                                             (ieval qq68 qq76))) :); have qq79 := (@legal_auto _ _ _ qq38 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty h) qq67 :); have qq80 := (Plot.app
                                             (@legal_ieval_const qq28.obj qq2.obj qq29 qq67) qq71 :); have qq81 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq79 (Plot.app (Plot.asLegal qq5 qq67) qq80) :);
                                             have qq82 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ qq33 qq34 qq67) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq78 qq81) :); have qq83 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                             (fixed ℕ)) 0 qq67 :); have qq84 := (Transfer.Prog.plot_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq82 qq83) qq70 :); (@Plot.app _ _ _ _ _ _ _ _ qq72
                                             (fun i => cell (h - qq4 (ieval qq29 (ieval qq68 i))) 0 (qq69 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq75 qq84) :) :); have qq87 := (@plot_fun qq28 (fun i => NSA.Obj.El (Window U (h - qq4
                                             (ieval qq29 i)))) (fun i x => Obj.Flag V) qq6 (Flag.space C) (fun i => instLawElInternalSpaceDyn (Window U (h - qq4 (ieval qq29 i)))) (fun i x => Flag.instLawSpace) (fun i w => Y (qq30 i) (cell
                                             (h - qq4 (ieval qq29 i)) 0 w)) qq86 :); (Plot.app qq66 qq87 :) :); have qq90 := (@plot_fun qq2 (fun i => NSA.Obj.El qq7) (fun i x => Scale.R G) qq6 (Space.witness qq6) (fun i =>
                                             instLawElInternalSpaceDyn qq7) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => price (net c g (h - qq4 i)) fun w => Y x (cell (h - qq4 i) 0 w)) qq88 :);
                                             (Plot.app qq27 qq90 :) :); (@plot_fun qq1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Scale.R G) qq6 (Space.witness qq6) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x =>
                                                                           Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => ravg fun x => price (net c g (h - t)) fun w => Y x (cell (h - t) 0 w)) qq91 :))
  have fe (t j) (e : j = h-t) [Testable (Window U j)] : f t = alarm c g Y j := by subst j; rfl
  have step t (th : t < h) : G.res (1/48) * f t ≤ₐ[a.d] f (t+1) := by
    have u : (h-(t+1))+1=h-t := by (suffices qqq0 : ∀ (t : ℕ) {h : ℕ}, t < h → h - (t + 1) + 1 = h - t from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let qq11 := t + 1
                                       have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 t qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ qq2
                                         (@Transfer.Prog.models_empty qq1) qq3 :); have qq27 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 h qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ h _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq7 :); have qq26 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), qq2
                                         (qq9.run i) < qq4 (qq9.run i)) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => qq4 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq5 qq9) :);
                                         have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq2 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :);
                                         have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq13 (@Transfer.tr_std qq9.stage ℕ 1) :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@instAddHy._proof_1 ℕ instAddNat t 1) _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i => qq2 (qq9.run i) + 1) qq12 qq15 :);
                                         have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h qq11) _ qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (h - qq11) _ (fun i => qq4
                                         (qq9.run i) - (qq2 (qq9.run i) + 1)) (@Transfer.Prog.models_empty qq9.stage) qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq18
                                         (@Transfer.tr_std qq9.stage ℕ 1) :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (h - qq11) 1) _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ t _ (fun i => qq2 (qq9.run i)) qq12 (Rep.reidx qq3 qq9) :); have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h t) _ qq21 :); have qq24 := (fun
                                         (qq23 : ShelfModel.Sample) => qqq0 _ (qq10 qq23) :); have qq25 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq20 qq22) qq24 :); (Transfer.doneBase qq9.stage _ qq25 :) :);
                                         (Transfer.dischargeProof _ _ _ th _ qq8 qq26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq27 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq29 :)
                                       exact Transfer.doneClose _ _ qq31); rename_i qqc1 qqc0; clear h Y qqc1 qqc0 silent q small test ly sub this f lf fe t th; intro t h th); omega
    have := test _ (u.trans_le (sub t))
    rw [fe _ _ u, show G.res (1/48) = 1/48 by (set_option backward.isDefEq.respectTransparency false in
                                               have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
                                               let qq3 := Scale.res G (1 / 48)
                                               let qq4 : (Scale.R G) := 1 / 48
                                               have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                               let qq7 := Scale.R.val qq3
                                               let qq8 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 48)
                                               let qq9 := Tropic.Op.sub qq6 qq7 qq8
                                               let qq10 := 1 / 48 - qq7
                                               let qq11 := Tropic.Step.one qq6
                                               let qq12 : (Tropic.Basis qq6) := { base := nat_lit 9, env := Tropic.fork qq6 (nat_lit 1) (Tropic.fork qq6 (nat_lit 0) (fun (h : ℕ) => qq9) fun (h : ℕ) => qq8) (Tropic.fork qq6 (nat_lit 2) (fun
                                                 (h : ℕ) => qq7) (Tropic.fork qq6 (nat_lit 3) (fun (h : ℕ) => qq10) fun (h : ℕ) => qq11)) }
                                               have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 0 qq9 9 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 qq8 9 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 2 qq7 9 rfl rfl)
                                                 (Tropic.Op.subRow qq6 qq7 qq8)
                                               have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 3 qq10 9 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 2 qq7 9 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 qq8 9 rfl rfl)
                                                 (Tropic.Op.subRow qq6 qq8 qq7)
                                               have qq15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq13) _ (Tropic.Lin.rzNeg _ _ _ qq14)
                                               have qq26 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq11 qq10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.R.mod G qq4))
                                               have qq29 := Tropic.checked qq6 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9 0)))))) 9 rfl rfl
                                               have qq35 := fun (qq1 : ¬qq3 = qq4) => have qq19 := (fun (qq17 : Tropic.Good qq6 false false qq9) => qq1 (@Iff.mpr _ _ (@RTrop.eq G qq3 qq4) (@Iff.mpr _ _
                                                 (@Tropic.Op.eqSub qq6 qq7 qq8) qq17)) :); have qq22 := (fun (qq21 : qq7 = Scale.R.val qq4) => qq1 (@Iff.mpr _ _ (@RTrop.eq G qq3 qq4) qq21) :); have qq23 := (Tropic.Op.impApp _ _
                                                 (@Scale.R.gap G qq3 qq4) (Iff.mpr (@Iff.refl _) qq22) :); have qq25 := (fun (qq20 : ¬Tropic.Cmp qq6 (Scale.v G) qq11 qq9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (qq7 - Scale.R.val qq4))
                                                 (@Iff.refl _) qq23 (@Iff.mpr _ _ (@Iff.refl _) qq20) :); have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq12 4 qq11 9 rfl rfl) _ _
                                                 (Tropic.spot_intro qq6 qq12 0 qq9 9 rfl rfl) (Classical.byContradiction qq25) (Tropic.Step.cmp_z _ _ _ _ qq26) (Tropic.Mag.rootMark qq6 (Scale.v G)) :); have qq31 := (fun
                                                 (qq16 : Tropic.Cmp qq6 (Tropic.Step.two qq6) qq9 qq10) => have qq28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq12 0 qq9 9 rfl rfl) _ _
                                                 (Tropic.spot_intro qq6 qq12 3 qq10 9 rfl rfl) qq16 qq19 (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro qq6 qq12 3 qq10 9 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 4 qq11 9 rfl rfl) qq26 (Tropic.Step.cmp_link _ _ _ _ qq16 qq19) _ (Tropic.Mag.plus _ _ _ _ qq27 _ qq28) qq29 :);
                                                 (Tropic.Mag.finish _ _ qq30 :) :); have qq32 := (Tropic.Lin.ofSmall qq6 qq12 false qq9 false qq10 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro qq6 qq12 3 qq10 9 rfl rfl) qq31 :);
                                                 have qq33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq15) (Tropic.Pack.spot (Nat.pow 9 3)) qq32 :);
                                                 (Tropic.Lin.finish qq6 qq12 false qq9 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) qq33 0
                                                    (@Tropic.checked qq6 qq12 _ 9 rfl rfl) qq19 :)
                                               exact Classical.byContradiction qq35)]
    exact decline bal q ex large (by (suffices qqq0 : ∀ (t : ℕ) {h : ℕ}, t < h → h - (t + 1) < h from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have qq28 := fun (qq1 : ShelfModel.Stage) => have qq26 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 t qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ qq2
                                           (@Transfer.Prog.models_empty qq1) qq3 :); have qq24 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 h qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ h _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq7 :); have qq23 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), qq2
                                           (qq9.run i) < qq4 (qq9.run i)) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => qq4 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq5 qq9) :);
                                           have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => qq2 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :);
                                           have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq12 (@Transfer.tr_std qq9.stage ℕ 1) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instAddHy._proof_1 ℕ instAddNat t 1) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => qq2 (qq9.run i) + 1) qq11 qq14 :);
                                           have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h (t + 1)) _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (h - (t + 1)) _ (fun i =>
                                           qq4 (qq9.run i) - (qq2 (qq9.run i) + 1)) (@Transfer.Prog.models_empty qq9.stage) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ (fun i => qq4 (qq9.run i)) qq17
                                           (Rep.reidx qq5 qq9) :); have qq19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq18 :); have qq21 := (fun (qq20 : ShelfModel.Sample) => qqq0 _ (qq10 qq20) :);
                                           (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq19 qq21) :) :); (Transfer.dischargeProof _ _ _ th _ qq8 qq23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std qq1 Type ℕ) qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq26 :)
                                         exact Transfer.doneClose _ _ qq28); rename_i qqc2 qqc1 qqc0; clear h Y qqc2 qqc1 silent q small test ly sub qqc0 f lf fe t th u this; intro t h th); omega)
  have d := ascend_decay (lf := by exact fun I => lf I) a f (1/48) (by norm_num) (by norm_num) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let qq2 : (Hy ℝ) := hnatCast (Clock.q a)
                                                                                                    have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                    let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                                                    let qq6 := Tropic.Step.one qq5
                                                                                                    have qq8 := fun (qq3 : Tropic.Good qq5 false false qq6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq3)
                                                                                                    let qq9 : (Hy ℝ) := hnatCast a.L
                                                                                                    have qq10 := @Iff.mp _ (¬Tropic.Cmp qq5 qq9 qq2 qq6) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G a))
                                                                                                    let qq11 : (Tropic.Basis qq5) := { base := 9, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq6) (Tropic.fork qq5 1 (fun h => qq2)
                                                                                                                                         fun h => Tropic.Step.cost qq5 qq2)) (Tropic.fork qq5 3 (fun h_1 => hnatCast h) (Tropic.fork qq5 4
                                                                                                      (fun h => qq9) fun h => Tropic.Step.cost qq5 qq9)) }
                                                                                                    have qq12 := Tropic.spot_intro qq5 qq11 2 (Tropic.Step.cost qq5 qq2) 9 rfl rfl
                                                                                                    have qq13 := Tropic.Mag.twoMark qq5 (Tropic.Mag.join qq5 qq9 qq2)
                                                                                                    let qq14 := Tropic.Step.two qq5
                                                                                                    have qq15 := Tropic.Mag.weak _ _ _ qq14 _ _ (Tropic.spot_intro qq5 qq11 1 qq2 9 rfl rfl) _ _ qq12 (Tropic.Step.cost_lb qq5 qq2)
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ qq10) qq13
                                                                                                    have qq16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 _ _ qq2 _ (@Tropic.spot_intro qq5 _ 2 _ 9 rfl rfl)
                                                                                                      (@Tropic.Mag.rightMark qq5 _ _ qq2 (@Tropic.Mag.rootMark qq5 _))) _ qq15
                                                                                                    have qq17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _
                                                                                                      (@Tropic.spot_intro qq5 _ 0 qq6 9 rfl rfl))) _ qq16
                                                                                                    have qq18 := Tropic.checked qq5 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 9 1))))))) 9 rfl rfl
                                                                                                    have qq19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq11 0 qq6 9 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro qq5 qq11 1 qq2 9 rfl rfl) qq10 qq8 _ qq17 qq18
                                                                                                    have qq20 := Tropic.spot_intro qq5 qq11 3 (hnatCast h) 9 rfl rfl
                                                                                                    have qq21 := Tropic.spot_intro qq5 qq11 5 (Tropic.Step.cost qq5 qq9) 9 rfl rfl
                                                                                                    have qq22 := @Iff.mp _ (¬Tropic.Cmp qq5 qq14 qq9 qq6) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G a))
                                                                                                    have qq23 := Tropic.Mag.weak qq5 qq11 (Tropic.Mag.join qq5 qq9 qq2) qq14 qq9 (Tropic.Pack.spot (Nat.pow 9 4))
                                                                                                      (Tropic.spot_intro qq5 qq11 4 qq9 9 rfl rfl) (Tropic.Step.cost qq5 qq9) (Tropic.Pack.spot (Nat.pow 9 5)) qq21
                                                                                                      (Tropic.Step.cost_lb qq5 qq9) (Tropic.Step.cmp_z _ _ _ _ qq22) qq13
                                                                                                    have qq24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 qq11 _ qq9 _ (@Tropic.spot_intro qq5 qq11 5 _ 9 rfl rfl)
                                                                                                      (@Tropic.Mag.leftMark qq5 _ qq9 qq2 (@Tropic.Mag.rootMark qq5 _))) _ qq23
                                                                                                    have qq28 := fun (qq1 : ¬Grow qq2 (hnatCast h) 1) => have qq25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq5 qq11 _ _
                                                                                                      (@Tropic.Mag.ofUnit qq5 qq11 _ _ (@Tropic.Mag.ofOne qq5 qq11 _ (Tropic.spot_intro qq5 qq11 0 qq6 9 rfl rfl))) _
                                                                                                      (@Tropic.Mag.weak qq5 qq11 _ qq14 _ _ qq20 qq9 _ (@Tropic.spot_intro qq5 qq11 4 qq9 9 rfl rfl) small
                                                                                                      (@Tropic.Step.cmp_z qq5 qq2 _ qq6 qq1) qq13)) _ qq24 :); have qq26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro qq5 qq11 0 qq6 9 rfl rfl) _ _ qq20 qq1 qq8 _ qq25 (@Tropic.checked qq5 qq11 _ 9 rfl rfl) :);
                                                                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq19 qq26) :)
                                                                                                    exact Classical.byContradiction qq28)) step
  have := test 0 (by (suffices qqq0 : ∀ {h : ℕ}, 0 ≤ h from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have qq11 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ 0) :); have qq9 := (fun
                           (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 h qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                           ρ.1.2 ≤ ρ.2) _ _ qq5 :); have qq8 := (Transfer.finish _ _ qq6 (fun (qq7 : ShelfModel.Sample) => @qqq0 (qq2 qq7)) :); (Transfer.doneBase qq1 _ qq8 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq9 :)
                         exact Transfer.doneClose _ _ qq11); rename_i qqc1 qqc0; clear h Y qqc1 qqc0 silent q small test ly sub this f lf fe step d; intro h); omega)
  rw [fe 0 h (by (suffices qqq0 : ∀ {h : ℕ}, h = h - 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have qq11 := fun (qq1 : ShelfModel.Stage) => have qq9 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 h qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2
                       (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq4 (@Transfer.tr_std qq1 ℕ 0) :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instSubHy._proof_1 ℕ instSubNat h 0) _ qq5 :); have qq8 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq3 qq6) (fun (qq7 : ShelfModel.Sample) => @qqq0 (qq2 qq7)) :); (Transfer.doneBase qq1 _ qq8 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq9 :)
                     exact Transfer.doneClose _ _ qq11); rename_i qqc2 qqc1 qqc0; clear h Y qqc2 qqc1 silent q small test ly sub qqc0 f lf fe step d; intro h); simp),fe h 0 (by 
                                               (suffices qqq0 : ∀ {h : ℕ}, 0 = h - h from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have qq12 := fun (qq1 : ShelfModel.Stage) => have qq10 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 h qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ h _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2 qq4 qq3 :);
                                                     have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h h) _ qq5 :); have qq7 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std qq1 ℕ 0) qq6 :);
                                                     have qq9 := (Transfer.finish _ _ qq7 (fun (qq8 : ShelfModel.Sample) => @qqq0 (qq2 qq8)) :); (Transfer.doneBase qq1 _ qq9 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq10 :)
                                                   exact Transfer.doneClose _ _ qq12); rename_i qqc2 qqc1 qqc0; clear h Y qqc2 qqc1 silent q small test ly sub qqc0 f lf fe step d; intro h); simp)] at d
  have zero : alarm c g Y 0 ≤ 0 := by
    unfold alarm price; (suffices qqq0 : ∀ (i : NSA.Obj.El (Book U J k h)), ((variance fun w => Y i (cell 0 0 w)) - 100 * edge (net c g 0) fun w => Y i (cell 0 0 w)) ≤ 0 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            rename_i qqi1 qqi2 qqi3 qqi4 _ qqi5 _ _ qqi6 _
                            let qq3 := Book U J k h
                            have qq22 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
                            have qq42 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V qq1 :); have qq6 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl (GermKit.U.standard Type)) (Window U 0) qq1 :); have qq7 := (Plot.app (Plot.app (@legal_variance G kx C qq1) qq5) qq6 :); have qq9 := (plot_proof (fun (qq8 : NSA.Obj.El qq1.obj) => this) :);
                              have qq10 := (@Plot.app _ _ _ _ _ _ _ _ qq7 (fun (qq8 : NSA.Obj.El qq1.obj) => this) qq9 :); have qq12 := (fun (qq11 : NSA.Obj.El qq1.obj) => @instNonemptyElWindow _ qqi2 0 :);
                              have qq13 := (@Plot.app _ _ _ _ _ _ _ _ qq10 qq12 (plot_proof qq12) :); have qq26 := (fun (qq14 : Probe) (qq15 : NSA.Obj.El (Arr qq14.obj qq1.obj)) (qq16 : NSA.Obj.El qq14.obj → NSA.Obj.El (Window U 0))
                              (qq17 : Plot qq16) => have qq18 := (Plot.app (@legal_ieval_const qq14.obj qq1.obj qq15 qq14) (plot_id qq14) :); have qq19 := (Plot.app (ly qq14) (Plot.app (Plot.asLegal qq4 qq14) qq18) :); have qq21 := (fun
                              (qq20 : NSA.Obj.El qq14.obj) => @cell._proof_1 U 0 0 (qq16 qq20) :); have qq23 := (@legal_auto _ _ _ qq22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) 0) 0) qq14 :); have qq24 := (Transfer.Prog.plot_push _ (fun ρ =>
                              Std.Window ρ.1.1.2 ρ.1.2) qq23 qq17 :); (@Plot.app _ _ _ _ _ _ _ _ qq19 (fun i => cell 0 0 (qq16 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq21 qq24) :) :); have qq27 := (@plot_fun qq1 (fun i => NSA.Obj.El
                              (Window U 0)) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn (Window U 0)) (fun i x => Flag.instLawSpace) (fun i w => Y (qq2 i) (cell 0 0 w)) qq26 :);
                              have qq28 := (Plot.app (@Scale.legal_sub G qq1) (Plot.app qq13 qq27) :); have qq29 := (@legal_auto _ _ _ (Scale.instAllLegalR G) 100 qq1 :); have qq30 := (Plot.app (Plot.app
                              (@legal_edge G kx C qq1) qq5) qq6 :); have qq31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U qq1 :); have qq32 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app qq30 qq31) (fun
                              (qq8 : NSA.Obj.El qq1.obj) => this) qq9 :); have qq34 := (plot_proof (fun (qq33 : NSA.Obj.El qq1.obj) => qqi1) :); have qq35 := (@Plot.app _ _ _ _ _ _ _ _ qq32 (fun (qq33 : NSA.Obj.El qq1.obj) => qqi1) qq34 :);
                              have qq36 := (@Plot.app _ _ _ _ _ _ _ _ qq35 qq12 (plot_proof qq12) :); have qq38 := (plot_proof (fun (qq37 : NSA.Obj.El qq1.obj) => qqi2) :); have qq39 := (@Plot.app _ _ _ _ _ _ _ _ qq36 (fun
                              (qq37 : NSA.Obj.El qq1.obj) => qqi2) qq38 :); have qq40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net (Window U 0) U)) (net c g 0) qq1 :); have qq41 := (Plot.app (Plot.app (@Scale.legal_mul G qq1) qq29)
                              (Plot.app (Plot.app qq39 qq40) qq27) :); (Plot.app qq28 qq41 :)
                            have qq43 := @instNonemptyElWindow _ qqi2 0
                            have qq44 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                              (variance fun w => Y i (cell 0 0 w)) - 100 * edge (net c g 0) fun w => Y i (cell 0 0 w)) qq42
                            have qq45 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                            have qq46 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qqi3) qq45
                            have qq47 := @instHFiniteWindow _ (@instHFiniteOfTestable _ qqi1) h
                            have qq48 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qqi1) qq47
                            have qq49 := @instHFiniteProdObj _ _ qq46 (@instHFiniteProdObj _ _ (instHFiniteHFin k) qq48)
                            have qq50 := @instHFiniteArr _ _ (instHFiniteHFin (h * (k + 1))) qq49
                            have qq51 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
                            have qq52 := @instNonemptyElProdObj _ _ qqi4 (@instNonemptyElProdObj _ _ qq51 qq51)
                            have qq53 := @instNonemptyElProdObj _ _ qqi2 (@instNonemptyElWindow _ qqi2 h)
                            have qq54 := @instNonemptyElProdObj _ _ qq52 (@instNonemptyElProdObj _ _ qqi5 qq53)
                            have qq55 := @instNonemptyElArr (HFin (h * (k + 1))) _ qq54
                            let qq56 := HDist.measure (HDist.unif qq3)
                            have qq57 := @HMeasure.slim_of_testable _ qq56 qqi6
                            have qq58 := @instModMassMeasure qq3 G (HDist.unif qq3)
                            have qq59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq56) (fun i => (variance fun w => Y i (cell 0 0 w)) - 100 * edge (net c g 0) fun w => Y i (cell 0 0 w)) qq44
                            have qq60 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq57) 0 rfl
                            have qq61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq57 qq58 _ (@instSupportSupp qq3 qq56)
                            have qq62 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq59 qq60 True.intro qqq0)); intro x
    let F w := Y x (cell 0 0 w)
    have v : variance F = 0 := by
      unfold variance; (suffices qqq0 : ∀ (i : NSA.Obj.El (Window U 0)), @Eq (Scale.R G) (@ravg G (Window U 0) instHFiniteOfTestable _ (fun i' => Flag.d (F i) (F i') ^ 2)) 0 from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qqi1 _ _ _ _ _ _ _ _
                           let qq3 := Window U 0
                           have qq23 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
                           have qq36 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) qq3 qq1 :); have qq7 := (plot_proof (fun
                             (qq6 : NSA.Obj.El qq1.obj) => this) :); have qq8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G qq1) qq5) (fun (qq6 : NSA.Obj.El qq1.obj) => this) qq7 :); have qq10 := (fun
                             (qq9 : NSA.Obj.El qq1.obj) => @instHFiniteOfTestable _ this :); have qq11 := (@Plot.app _ _ _ _ _ _ _ _ qq8 qq10 (plot_proof qq10) :); have qq13 := (fun (qq12 : NSA.Obj.El qq1.obj) =>
                             @instNonemptyElWindow _ qqi1 0 :); have qq14 := (@Plot.app _ _ _ _ _ _ _ _ qq11 qq13 (plot_proof qq13) :); have qq34 := (fun (qq15 : Probe) (qq16 : NSA.Obj.El (Arr qq15.obj qq1.obj))
                             (qq17 : NSA.Obj.El qq15.obj → NSA.Obj.El qq3) (qq18 : Plot qq17) => have qq19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V qq15 :); have qq20 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (Book U J k h)) x qq15 :); have qq22 := (fun (qq21 : NSA.Obj.El qq15.obj) => @cell._proof_1 U 0 0 (qq2 (ieval qq16 qq21)) :); have qq24 := (@legal_auto _ _ _ qq23 (Transfer.Prog.push
                             ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                             (GermKit.U.standard Type) Transfer.Prog.empty U) 0) 0) qq15 :); have qq25 := (Plot.app (@legal_ieval_const qq15.obj qq1.obj qq16 qq15) (plot_id qq15) :); have qq26 := (Transfer.Prog.plot_push _ (fun ρ =>
                             Std.Window ρ.1.1.2 ρ.1.2) qq24 (Plot.app (Plot.asLegal qq4 qq15) qq25) :); have qq27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (ly qq15) qq20) (fun i => cell 0 0 (qq2 (ieval qq16 i)))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ qq22 qq26) :); have qq28 := (Plot.app (Plot.app (@Flag.legal_d G kx C qq15) qq19) qq27 :); have qq30 := (fun (qq29 : NSA.Obj.El qq15.obj) => @cell._proof_1 U 0 0
                             (qq17 qq29) :); have qq31 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq30 (@Transfer.Prog.plot_push qq15 _ _ _ _ qq17 qq24 qq18) :); have qq32 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (ly qq15) qq20) (fun i =>
                             cell 0 0 (qq17 i)) qq31 :); (Plot.app (@Scale.legal_pow G 2 qq15) (Plot.app qq28 qq32) :) :); have qq35 := (@plot_fun qq1 (fun i => NSA.Obj.El qq3) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness
                             (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn qq3) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (qq2 i)) (F i') ^ 2) qq34 :); (Plot.app qq14 qq35 :)
                           have qq37 := @instHFiniteOfTestable _ this
                           have qq38 := @instNonemptyElWindow _ qqi1 0
                           have qq39 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                             ravg fun i' => Flag.d (F i) (F i') ^ 2) qq36
                           let qq40 := HDist.measure (HDist.unif qq3)
                           have qq41 := @HMeasure.slim_of_testable _ qq40 this
                           have qq42 := @instModMassMeasure qq3 G (HDist.unif qq3)
                           have qq43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq40) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2) qq39
                           have qq44 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq41) 0 rfl
                           have qq45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq41 qq42 _ (@instSupportSupp qq3 qq40)
                           have qq46 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ qq43 qq44 True.intro qqq0)); intro i; 
                                           (suffices qqq0 : ∀ (i_1 : NSA.Obj.El (Window U 0)), Flag.d (F i) (F i_1) ^ 2 = 0 from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               rename_i qqi1 _ _ _ _ _ _ _ _
                                               let qq3 := Window U 0
                                               have qq11 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
                                               have qq16 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V qq1 :); have qq6 := (@legal_auto _ _ _
                                                 (@Flag.instAllLegal G kx C V) (F i) qq1 :); have qq7 := (Plot.app (Plot.app (@Flag.legal_d G kx C qq1) qq5) qq6 :); have qq8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                 (Book U J k h)) x qq1 :); have qq10 := (fun (qq9 : NSA.Obj.El qq1.obj) => @cell._proof_1 U 0 0 (qq2 qq9) :); have qq12 := (@legal_auto _ _ _ qq11 (Transfer.Prog.push
                                                 ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                 (GermKit.U.standard Type) Transfer.Prog.empty U) 0) 0) qq1 :); have qq13 := (Transfer.Prog.plot_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) qq12 qq4 :); have qq14 := (@Plot.app _ _ _ _ _ _ _ _
                                                 (Plot.app (ly qq1) qq8) (fun i => cell 0 0 (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq10 qq13) :); (Plot.app (@Scale.legal_pow G 2 qq1) (Plot.app qq7 qq14) :)
                                               have qq17 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x =>
                                                 Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F i) (F i_1) ^ 2) qq16
                                               have qq18 := @instHFiniteOfTestable _ this
                                               have qq19 := @instNonemptyElWindow _ qqi1 0
                                               let qq20 := HDist.measure (HDist.unif qq3)
                                               have qq21 := @HMeasure.slim_of_testable _ qq20 this
                                               have qq22 := @instModMassMeasure qq3 G (HDist.unif qq3)
                                               have qq23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq20) (fun i_1 => Flag.d (F i) (F i_1) ^ 2) qq17
                                               have qq24 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq21) 0 rfl
                                               have qq25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq21 qq22 _ (@instSupportSupp qq3 qq20)
                                               have qq26 := @Scale.instIsStrictOrderedRingR G
                                               exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ qq23 qq24 True.intro qqq0)); intro j
      have : i = j := by (suffices qqq0 : ∀ {U : Type} (i j : Std.Window U 0), i = j from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have qq25 := fun (qq1 : ShelfModel.Stage) => have qq23 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 U qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                               (GermKit.U.standard Type) _ U _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq4 (@Transfer.tr_std qq1 ℕ 0) :);
                               have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => Std.Window ρ.1.2 ρ.2) _ _ qq5 :); have qq22 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → Std.Window (qq2 (qq7.run i)) 0)
                               (qq9 : Rep qq7.stage i qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
                               (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq10 (@Transfer.tr_std qq7.stage ℕ 0) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                               Std.Window ρ.1.2 ρ.2) _ _ qq11 :); have qq20 := (fun (qq13 : Reidx qq7.stage) (qq14 : (i : ShelfModel.Sample) → Std.Window (qq2 (qq7.run (qq13.run i))) 0) (qq15 : Rep qq13.stage j qq14) => have qq18 := (fun
                               (qq16 : ShelfModel.Sample) => @qqq0 (qq2 (qq7.run (qq13.run qq16))) (qq8 (qq13.run qq16)) (qq14 qq16) :); have qq19 := (Transfer.finish _ _ (@Transfer.tr_eq _ _ _ i j _ qq14
                               (@Rep.reidx _ _ _ i qq8 qq9 qq13) qq15) qq18 :); (Transfer.doneBase qq13.stage _ qq19 :) :); (Transfer.discharge _ _ (Window U 0) _ _ qq12 qq20 :) :); (Transfer.discharge _ _ (Window U 0) _ _ qq6 qq22 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq23 :)
                             exact Transfer.doneClose _ _ qq25); rename_i qqc9 qqc8 _ _ _ _ _ qqc2 qqc1 qqc0; clear U c g X Y qqc9 qqc8 qqc2 qqc1 silent bal q ex test ly qqc0 f lf fe step this d x F i j; intro U i j); exact Unit.ext _ _
      simp [this]
    have ee := edge_nonneg (l := by exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (ly J_1) (legal_auto x J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ =>
      (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (legal_auto (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty U) 0) 0) J_1) a))) (net c g 0) F
    change variance F - 100 * edge _ F ≤ 0
    linarith only [ee,v]
  have gap := decay_mod a (a:=1/48) (by norm_num) (by (set_option backward.isDefEq.respectTransparency false in
                                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
                                                       have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                       let qq6 := Tropic.Step.one qq5
                                                       have qq7 := Tropic.Op.scaleMul _ _ _ (1 / 48) _ _ (Tropic.Op.divRow qq5 qq6 48) (Tropic.Op.oneRow qq5)
                                                       have qq8 := Tropic.spot_intro qq5 ({ base := 195, env := Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) (Tropic.fork qq5 1 (fun h => qq6) fun h => 1 / 48) }) 2 (1 / 48) 195 rfl rfl
                                                       have qq9 := Tropic.spot_intro qq5 ({ base := 195, env := Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) (Tropic.fork qq5 1 (fun h => qq6) fun h => 1 / 48) }) 0
                                                         (Tropic.Op.inv qq5 48) 195 rfl rfl
                                                       have qq10 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ qq8 _ _ qq9 _ _ qq7) 48
                                                       have qq11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 195 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 195 rfl rfl) 48 1 (@Tropic.Op.scaleInv _ _ 0 47
                                                         (@Tropic.Op.castRow _ 48))) _ qq10
                                                       have qq15 := fun (qq1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 1 (1 / 48))) => have qq12 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 195 2)))
                                                         (Tropic.Lin.ofSmall _ _ true qq6 true _ _ qq8 qq1) 48 :); have qq13 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq11) _ qq12 :);
                                                         (Tropic.Lin.finish qq5 ({ base := 195, env := Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) (Tropic.fork qq5 1 (fun h => qq6) fun h => 1 / 48) }) true qq6 true (Tropic.Pack.spot
                                                            (Nat.pow 195 1)) (@Tropic.spot_intro _ _ 1 _ 195 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 195 0)) 48)
                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 195 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 195 2)) 1)
                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 195 0)) 1))) 48)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 195 2))) 48)) qq13 0
                                                            (@Tropic.checked qq5 _ _ 195 rfl rfl) (Tropic.Step.pos_one qq5) :)
                                                       exact Classical.byContradiction qq15)) (by norm_num) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                 have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
                                                                                                                 have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                 let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                                                                 have qq6 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq5 48)
                                                                                                                 let qq7 := Tropic.Step.one qq5
                                                                                                                 have qq8 := Tropic.spot_intro qq5
                                                                                                                   ({ base := 385, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) fun h => qq7) (Tropic.fork qq5 2
                                                                                                                   (fun h => 1 / 48) fun h => 1 - 1 / 48) }) 0 (Tropic.Op.inv qq5 48) 385 rfl rfl
                                                                                                                 have qq9 := Tropic.spot_intro qq5
                                                                                                                   ({ base := 385, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) fun h => qq7) (Tropic.fork qq5 2
                                                                                                                   (fun h => 1 / 48) fun h => 1 - 1 / 48) }) 1 qq7 385 rfl rfl
                                                                                                                 have qq10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ qq8 _ _ qq9 _ _ qq6)
                                                                                                                 have qq11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale qq5 _ _ _ (@Tropic.spot_intro qq5 _ 2 _ 385 rfl rfl) _ _ qq8 1 1
                                                                                                                   (@Tropic.Op.scaleMul qq5 qq7 _ _ 1 1 (@Tropic.Op.divRow qq5 qq7 _) (@Tropic.Op.oneRow qq5)))
                                                                                                                 have qq12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq11 48) _ (@Tropic.Lin.rzTimes qq5 _ _
                                                                                                                   (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 3 _ 385 rfl rfl) _ _
                                                                                                                   (@Tropic.spot_intro qq5 _ 2 _ 385 rfl rfl) qq7 _ qq9 (@Tropic.Op.subRow qq5 qq7 _)) 48)
                                                                                                                 have qq13 := Tropic.Lin.ofZero _ _ true qq7 _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq12)
                                                                                                                 have qq14 := Tropic.spot_intro qq5
                                                                                                                   ({ base := 385, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) fun h => qq7) (Tropic.fork qq5 2
                                                                                                                   (fun h => 1 / 48) fun h => 1 - 1 / 48) }) 3 (1 - 1 / 48) 385 rfl rfl
                                                                                                                 have qq18 := fun (qq1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 1 (1 - 1 / 48))) =>
                                                                                                                   have qq15 := (Tropic.Lin.ofSmall _ _ true qq7 true _ _ qq14 qq1 :); have qq16 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 385 3))) qq15 48 :);
                                                                                                                   (Tropic.Lin.finish qq5 ({ base := 385, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Op.inv qq5 48) fun h =>
                                                                                                                                               qq7) (Tropic.fork qq5 2 (fun h => 1 / 48) fun h => 1 - 1 / 48) }) true qq7 true (Tropic.Pack.spot
                                                                                                                      (Nat.pow 385 1)) (@Tropic.spot_intro _ _ 1 _ 385 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 385 0)) 48) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                      (Tropic.Pack.spot (Nat.pow 385 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 385 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                      (Nat.pow 385 0)) 1)))) 48) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 385 3))
                                                                                                                      (Tropic.Pack.spot (Nat.pow 385 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 385 1)))) 48))) (Tropic.Pack.times
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 385 3))) 48)) (Tropic.Lin.plus _ _ _ _ _ qq13 _ qq16) 46
                                                                                                                      (@Tropic.checked qq5 _ _ 385 rfl rfl) (Tropic.Step.pos_one qq5) :)
                                                                                                                 exact Classical.byContradiction qq18)) small
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 _ qqi5 _ qqi6 _ _
   let qq2 := alarm c g Y h
   have qq4 := @Scale.instIsStrictOrderedRingR G
   let qq5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq4 }
   have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
   let qq7 := Scale.res G ((1 / 48) ^ h)
   let qq8 := qq7 * qq2
   let qq9 := qq8 - alarm c g Y 0
   let qq10 := max qq9 0
   let qq11 := Tropic.Step.one qq5
   let qq12 := qq2 - 0
   let qq13 := max qq12 0
   let qq14 := Tropic.Step.zero qq5
   let qq15 := Tropic.Op.sub qq5 qq13 qq14
   let qq16 : (Tropic.Basis qq5) := { base := 17, env := Tropic.fork qq5 5 (Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq11) fun h => qq13)) (Tropic.fork qq5 3 (fun h => qq7) (Tropic.fork qq5 4
                                        (fun h => qq2) fun h => qq8))) (Tropic.fork qq5 8 (Tropic.fork qq5 6 (fun h => qq15) (Tropic.fork qq5 7 (fun h => qq9) fun h_1 => alarm c g Y 0)) (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h =>
     Tropic.Op.sub qq5 qq10 qq9) fun h => qq12) (Tropic.fork qq5 11 (fun h => qq14) fun h => Tropic.Op.sub qq5 qq13 qq12))) }
   have qq17 := Tropic.spot_intro qq5 qq16 8 (alarm c g Y 0) 17 rfl rfl
   have qq18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq16 7 qq9 17 rfl rfl) _ _ qq17 _ _ (Tropic.spot_intro qq5 qq16 5 qq8 17 rfl rfl) (Tropic.Op.subRow qq5 qq8 (alarm c g Y 0))
   have qq19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq5 qq16 _ _ (@Tropic.spot_intro qq5 qq16 9 _ 17 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq16 7 qq9 17 rfl rfl) qq10 _ (@Tropic.spot_intro qq5 qq16 0 qq10 17 rfl rfl)
     (@Tropic.Op.subRow qq5 qq10 qq9))
   have qq20 := Tropic.Lin.ofZero _ _ true qq8 _ (Tropic.Lin.rzPlus _ _ _ qq18 _ qq19)
   have qq21 := Tropic.Lin.ofGood _ _ true qq8 true _ _ qq17 zero
   have qq22 := Tropic.Lin.plus _ _ _ _ _ qq20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) qq21
   have qq24 := Tropic.Lin.ofGood _ _ true qq8 false _ _ (@Tropic.spot_intro qq5 qq16 9 _ 17 rfl rfl) (Tropic.Op.maxX qq5 qq9 qq14)
   have qq29 := fun (qq27 : Tropic.Good qq5 false false qq7) => @Iff.mp (0 < qq7) (¬Tropic.Good qq5 true true qq7) (Tropic.Op.ltNot qq5 qq14 qq7) (@And.left _ _ gap) (Tropic.Step.of_zero qq5 qq7 true qq27)
   have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq16 _ _ (@Tropic.spot_intro qq5 qq16 12 _ 17 rfl rfl) qq12 _ (@Tropic.spot_intro qq5 qq16 10 qq12 17 rfl rfl) qq13 _ (@Tropic.spot_intro qq5 qq16 2 qq13 17 rfl rfl)
     (@Tropic.Op.subRow qq5 qq13 qq12)) _ (@Tropic.Lin.rzNeg qq5 qq16 _ (@Tropic.Lin.radd qq5 qq16 qq15 _ (Tropic.spot_intro qq5 qq16 6 qq15 17 rfl rfl) qq14 _ (@Tropic.spot_intro qq5 qq16 11 qq14 17 rfl rfl) qq13 _
     (@Tropic.spot_intro qq5 qq16 2 qq13 17 rfl rfl) (@Tropic.Op.subRow qq5 qq13 qq14)))
   have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq16 _ (@Tropic.Lin.radd qq5 qq16 qq12 _ (@Tropic.spot_intro qq5 qq16 10 qq12 17 rfl rfl) qq14 _ (@Tropic.spot_intro qq5 qq16 11 qq14 17 rfl rfl) qq2 _
     (@Tropic.spot_intro qq5 qq16 4 qq2 17 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq14))) _ qq31
   have qq33 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) qq14)
   have qq34 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq5 qq16 11 qq14 17 rfl rfl) qq33
   have qq35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 11)) qq34 2
   have qq36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq32) _ qq35
   let qq40 := Tropic.Step.two qq5
   have qq41 := Tropic.Lin.ofZero _ _ false qq13 _ (@Tropic.Lin.rzNeg qq5 qq16 _ (@Tropic.Lin.radd qq5 qq16 qq15 _ (Tropic.spot_intro qq5 qq16 6 qq15 17 rfl rfl) qq14 _ (Tropic.spot_intro qq5 qq16 11 qq14 17 rfl rfl) qq13 _
     (Tropic.spot_intro qq5 qq16 2 qq13 17 rfl rfl) (@Tropic.Op.subRow qq5 qq13 qq14)))
   have qq42 := Tropic.Lin.ofGood _ _ false qq13 false _ _ (Tropic.spot_intro qq5 qq16 11 qq14 17 rfl rfl) rfl
   let qq46 := Scale.res G (hnatCast (Clock.q a))
   have qq48 := @Iff.mp _ (¬Tropic.Cmp qq5 qq46 qq11 qq10) (@Iff.refl _) d
   have qq67 := fun (qq65 : ¬Tropic.Good qq5 true false qq7) => @Iff.mp (0 < qq7) (¬Tropic.Good qq5 true true qq7) (Tropic.Op.ltNot qq5 qq14 qq7) (@And.left _ _ gap) (Tropic.Step.sign_cover _ _ qq65)
   have qq78 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq16 1 qq11 17 rfl rfl)
   have qq81 := Tropic.Mag.ofUnit _ _ qq46 _ qq78
   have qq83 := Tropic.Mag.weak qq5 qq16 qq46 qq46 qq11 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro qq5 qq16 1 qq11 17 rfl rfl) qq7 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro qq5 qq16 3 qq7 17 rfl rfl) (And.right
     (@And.right _ _ gap)) (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.rootMark qq5 qq46)
   have qq87 := Tropic.checked qq5 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
     (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))) 17 rfl rfl
   have qq89 := fun (qq1 : ¬AlmostLE (Clock.d a) qq2 0) => have qq47 := (fun (qq45 : ¬Tropic.Cmp qq5 qq46 qq11 qq13) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq45) :); have qq49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq47)
     (Tropic.Step.cmp_z _ _ _ _ qq48) :); have qq51 := (fun (qq39 : ¬Tropic.Cmp qq5 qq40 qq13 qq15) => have qq43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq16 6 qq15 17 rfl rfl) qq39 :);
     have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 11)) qq42 (Tropic.Pack.spot (Nat.pow 17 6)) qq43 :); (Tropic.Lin.finish qq5 qq16 false qq13 false (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.spot_intro qq5 qq16 2 qq13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ qq41 _ qq44) 0 (@Tropic.checked qq5 qq16 _ 17 rfl rfl) qq49 :) :); have qq53 := (fun
     (qq38 : ¬Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq13 qq12)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq51) qq49 (Tropic.Op.maxComp qq5 qq12 qq14 qq38) :); have qq54 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction qq53) :); have qq55 := (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (@Tropic.spot_intro qq5 qq16 12 _ 17 rfl rfl) qq54 :); have qq60 := (fun (qq57 : Tropic.Good qq5 true true qq15) =>
     have qq58 := (Tropic.Step.sign_zero _ qq15 (Tropic.Op.maxY qq5 qq12 qq14) qq57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq51) qq49 qq58 :) :); have qq62 := (fun (qq30 : ¬Tropic.Promo qq5 true qq15 qq2) =>
     have qq37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 4 qq2 17 rfl rfl) qq30 :); have qq56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) qq37 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 12))) qq55 :); (Tropic.Lin.finish qq5 qq16 true qq15 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro qq5 qq16 6 qq15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 12))))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq56) 0 (@Tropic.checked qq5 qq16 _ 17 rfl rfl) qq60 :) :); have qq63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq62) :);
     have qq64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq51) qq49 :); have qq70 := (fun (qq68 : ¬Tropic.Good qq5 true false qq2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq62)
     (Tropic.Step.sign_cover _ _ qq68) :); have qq71 := (Tropic.Step.prod_sign qq5 qq7 qq2 qq8 rfl false false (Classical.byContradiction qq67) (Classical.byContradiction qq70) :); have qq73 := (fun (qq26 : Tropic.Good qq5 true true qq8) =>
     Tropic.Step.prod_nz qq5 qq7 qq2 qq8 rfl qq29 (Tropic.Step.cmp_link _ qq40 _ _ qq63 qq64) (Tropic.Step.sign_zero _ _ qq71 qq26) :); have qq75 := (fun (qq3 : ¬Tropic.Promo qq5 true qq8 qq10) =>
     have qq23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 0 qq10 17 rfl rfl) qq3 :); have qq25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) qq23 (Tropic.Pack.spot
     (Nat.pow 17 9)) qq24 :); (Tropic.Lin.finish qq5 qq16 true qq8 true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro qq5 _ 5 qq8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot
     (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 9))))
     (Tropic.Lin.plus _ _ _ _ _ qq22 _ qq25) 0 (@Tropic.checked qq5 qq16 _ 17 rfl rfl) qq73 :) :); have qq76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq75) :); have qq77 := (Tropic.Step.prod_nz qq5 qq7 qq2 qq8 rfl qq29
     (Tropic.Step.cmp_link _ qq40 _ _ qq63 qq64) :); have qq79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 1 qq11 17 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 2 qq13 17 rfl rfl) (Classical.byContradiction qq47)
     (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.rootMark qq5 qq46) :); have qq80 := (Tropic.Mag.ofUnit _ _ qq46 _ (@Tropic.Mag.negUnit qq5 qq16 _ (@Tropic.Mag.ofMul qq5 qq16 qq7 _ (@Tropic.spot_intro qq5 qq16 3 qq7 17 rfl rfl) qq2 _
     (Tropic.spot_intro qq5 qq16 4 qq2 17 rfl rfl) qq8 _ (Tropic.spot_intro qq5 qq16 5 qq8 17 rfl rfl) rfl qq77)) :); have qq82 := (Tropic.Mag.plus _ _ _ _ qq79 _ qq80 :); have qq84 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq16 2 qq13 17 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 6 qq15 17 rfl rfl) (Classical.byContradiction qq51) qq49 (Tropic.Mag.twoMark qq5 qq46) :); have qq85 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq83 _ qq84) _ (@Tropic.Mag.plus qq5 qq16 qq46 _ (@Tropic.Mag.weak qq5 qq16 qq46 qq40 qq15 _ (Tropic.spot_intro qq5 qq16 6 qq15 17 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq16 4 qq2 17 rfl rfl) qq63 qq64
     (Tropic.Mag.twoMark qq5 qq46)) _ (@Tropic.Mag.weak qq5 qq16 qq46 qq40 qq8 _ (Tropic.spot_intro qq5 qq16 5 qq8 17 rfl rfl) qq10 _ (Tropic.spot_intro qq5 qq16 0 qq10 17 rfl rfl) qq76 qq77 (Tropic.Mag.twoMark qq5 qq46))) :);
     have qq86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq81 _ qq82) _ qq85 :); have qq88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 0 qq10 17 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 1 qq11 17 rfl rfl) qq48
     (Tropic.Step.cmp_link _ qq40 _ _ qq76 qq77) _ qq86 qq87 :); (Tropic.Mag.finish _ _ qq88 :)
   exact Classical.byContradiction qq89)

set_option maxHeartbeats 4000000 in
/-- Expansion at tower top: execute DAG from any would-be witness
(with initial perturbation). -/
theorem expands [a.Fast] (bal : Balanced g) (ex : Expands a.d V c)
    (vol : V.dim ≼ₐ[a.d] 1)
    (large : 32000000 ≤ G.res k)
    (kb : (k:ℝˢ) ≼ 1)
    (small : (h : ℝˢ) ≼ a.L)
    (test : ∀ i ≤ h, Testable (Window U i)) :
    Expands a.d V (net c g h) := by
  intro F lF vF
  let z : Window U h := Classical.ofNonempty
  obtain ⟨Y,q⟩ := DAG.run a (n:=h*(k+1)) (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q3 := k + 1
                                              let q4 : (Hy ℝ) := hnatCast (h * q3)
                                              let q5 : (Hy ℝ) := hnatCast (Clock.t a)
                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                              let q9 := Tropic.Step.two q8
                                              let q10 : (Hy ℝ) := hnatCast a.L
                                              let q11 : (Hy ℝ) := hnatCast a.g
                                              let q12 := q10 * q11
                                              let q13 := Tropic.Step.one q8
                                              have q14 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q13) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G a))
                                              have q15 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q13) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G a))
                                              have q16 := Tropic.Step.prod_sign q8 q10 q11 q12 rfl false false (Cash.NSARules.nat_nonneg a.L) (Cash.NSARules.nat_nonneg a.g)
                                              let q17 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                              have q18 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q17
                                              have q19 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q10 _ _ _ 1 q18
                                              have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                              let q21 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 1 q17
                                              have q22 := Tropic.X.NF.mul q8 q10 q11 q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 1 (@Cash.Proof.eps (Hy ℝ)
                                                (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q17) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q21) (@Eq.refl (Hy ℝ) q12)
                                                (Tropic.X.NF.atom q8 q10) (Tropic.X.NF.atom q8 q11) q20
                                              have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                              have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q24)
                                              have q26 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q23 q25
                                              have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q12) (Tropic.X.NF.atom q8 q5) q22 q26
                                              have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q5 q12) (@Clock.t_trigger G a))
                                              have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q32 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q21)
                                              have q33 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q31 q32
                                              have q37 := fun (q6 : ¬Tropic.Cmp q8 q9 q12 q5) => have q30 := (Tropic.X.D.small q8 true q12 true q5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q24)
                                                (Tropic.X.NF.atom q8 q5) q6 :); have q34 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q30 q29) (Tropic.X.D.good _ _ q12 _ _ _ q27 q28) q33 :);
                                                have q35 := (Tropic.Step.sign_zero _ _ q16 (Tropic.X.D.doneNeg _ _ _ _ _ q34 q22 q23) :);
                                                (Tropic.Step.prod_nz q8 q10 q11 q12 rfl (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.cmp_z _ _ _ _ q15) q35 :)
                                              have q38 := Tropic.Step.prod_nz q8 q10 q11 q12 rfl (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.cmp_z _ _ _ _ q15)
                                              have q39 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q38
                                              let q41 : (Hy ℝ) := hnatCast h
                                              let q42 : (Hy ℝ) := hnatCast q3
                                              let q43 : (Hy ℝ) := hnatCast k
                                              let q44 := q43 + hnatCast 1
                                              have q45 := Tropic.Op.aliasEq q8 q42 q44 (Cash.NSARules.nat_add k 1)
                                              have q46 := Tropic.Op.aliasEq q8 (hnatCast 1) q13 Cash.NSARules.nat_one
                                              have q47 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                              have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                              let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                              have q50 := Tropic.X.NF.scale q8 q13 (hnatCast 1) q49 q49 0 1 0 0 rfl q46 (Tropic.X.NF.one q8) q48
                                              let q51 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q43 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                              let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q51
                                              have q53 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q52 q49
                                              let q54 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q49 q52
                                              have q55 := Tropic.X.NF.add q8 q43 (hnatCast 1) q44 q52 q49 q54 rfl (Tropic.X.NF.atom q8 q43) q50 q53
                                              have q56 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q51
                                              have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                              have q58 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q49 q52
                                              have q59 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q48 q57 q58
                                              have q60 := Tropic.X.NF.scale q8 q44 q42 q54 q54 0 1 0 0 rfl q45 q55 q59
                                              let q61 := q41 * q42
                                              let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q41 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                              have q63 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q62
                                              have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                              have q65 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q41 _ _ _ 1 q56
                                              have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                              let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q62
                                              let q68 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q41 1 q51
                                              let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q68
                                              have q70 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q67 q69
                                              have q71 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q64 q66 q70
                                              let q72 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q69 q67
                                              have q73 := Tropic.X.NF.mul q8 q41 q42 q61 q67 q54 q72 (@Eq.refl (Hy ℝ) q61) (Tropic.X.NF.atom q8 q41) q60 q71
                                              have q74 := Tropic.Step.prod_sign q8 q41 q42 q61 rfl false false (Cash.NSARules.nat_nonneg h) (trop_hnatCast q3)
                                              have q75 := Tropic.Op.aliasEq q8 q4 q61 (Cash.NSARules.nat_mul h q3)
                                              have q76 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q68
                                              have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
                                              have q78 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q62
                                              have q79 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                              have q80 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q69 q67
                                              have q81 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q8) q69 q67 q49 q69 q67 q72 q77 q79 q80
                                              have q82 := Tropic.X.NF.scale q8 q61 q4 q72 q72 0 1 0 0 (@Eq.refl Bool true) q75 q73 q81
                                              have q83 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good q8 true q4 false q61 q72 q73 q74) q82
                                              have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q87 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                                              have q88 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q69 q67 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q68) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
                                                (⟨0, 1, 0⟩) q62) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q85 q86 q87
                                              have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q92 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q68) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
                                                (⟨0, 1, 0⟩) q62) q69 q67 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q90 q91 q87
                                              let q100 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => q41) (Tropic.fork q8 3 (fun h =>
                                                                                  q42) fun h => q61))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q10) fun h => q11) (Tropic.fork q8 7 (fun h => q12) (Tropic.fork q8 8 (fun h => q13)
                                                fun h => q43))) }
                                              have q103 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q100 5 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 6 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 7 q12 21 rfl rfl) (@Eq.refl
                                                (Hy ℝ) q12) q38
                                              have q104 := Tropic.Mag.negUnit q8 q100 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 7)))) q103
                                              have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q47 rfl
                                              have q110 := Tropic.X.NF.scale q8 q13 2 q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2)
                                                (Tropic.X.NF.one q8) q109
                                              have q113 := fun (q107 : ¬Tropic.Cmp q8 q9 2 q13) => have q108 := (Tropic.X.D.small _ false _ false q13 _ (Tropic.X.NF.one q8) q107 :); have q111 := (Tropic.X.D.donePos _ _ _ _
                                                (Tropic.X.D.scale _ _ _ _ _ _ _ _ q108 q109) q110 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q111) :)
                                              have q116 := fun (q114 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q114)
                                              have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q116
                                              have q118 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q100 8 q13 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 6 q11 21 rfl rfl) q15 q117
                                              have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q100 7 q12 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 0 q5 21 rfl rfl) (Classical.byContradiction q37) q38
                                                (Tropic.Mag.rootMark q8 q9)
                                              have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q139 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ)
                                                (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q51)
                                              have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q141 q142 q87
                                              have q162 := Tropic.checked q8 q100 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))))) 21 rfl rfl
                                              have q164 := fun (q1 : ¬Grow 2 q4 q5) => have q94 := (fun (q40 : Tropic.Good q8 false false q41) => have q84 := (Tropic.Step.prod_sign q8 q41 q42 q61 rfl true false
                                                (Tropic.Step.of_zero q8 q41 true q40) (trop_hnatCast q3) :); have q89 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q8 true q4 true q61 q72 q73 q84) q88 :);
                                                have q93 := (Tropic.Step.sign_zero _ _ q83 (Tropic.X.D.doneNeg _ _ _ _ _ q89 q82 q92) :); (Tropic.Step.cmp_z q8 q9 q4 q5 q1 q93 :) :); have q99 := (fun
                                                (q95 : Tropic.Good q8 false false q42) => have q96 := (Tropic.Step.prod_sign q8 q41 q42 q61 rfl false true (Cash.NSARules.nat_nonneg h) (Tropic.Step.of_zero q8 q42 true q95) :);
                                                have q97 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q8 true q4 true q61 q72 q73 q96) q88 :); have q98 := (Tropic.Step.sign_zero _ _ q83 (Tropic.X.D.doneNeg _ _ _ _ _ q97 q82 q92) :);
                                                (Tropic.Step.cmp_z q8 q9 q4 q5 q1 q98 :) :); have q101 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q100 2 q41 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 3 q42 21 rfl rfl) _ _
                                                (Tropic.spot_intro q8 q100 4 q61 21 rfl rfl) (@Eq.refl (Hy ℝ) q61) (Tropic.Step.prod_nz q8 q41 q42 q61 rfl q94 q99) :); have q102 := (Tropic.Mag.weak _ _ _ q9 _ _
                                                (Tropic.spot_intro q8 q100 2 q41 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 5 q10 21 rfl rfl) small q94 (Tropic.Mag.rootMark q8 q9) :); have q105 := (Tropic.Mag.plus _ _ _ _ q102 _
                                                (Tropic.Mag.ofUnit _ _ q9 _ q104) :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q101) _ q105 :); have q122 := (fun (q119 : ¬Tropic.Cmp q8 q9 q4 q61) =>
                                                have q120 := (Tropic.X.D.small q8 false q4 false q61 q72 q73 q119 :); (Tropic.Step.cmp_z q8 q9 q4 q5 q1 (Tropic.X.D.donePos _ _ _ _ q120 q82) :) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q8 q100 1 q4 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 4 q61 21 rfl rfl) (Classical.byContradiction q122) (Tropic.Step.cmp_z q8 q9 q4 q5 q1) (Tropic.Mag.rootMark q8 q9) :);
                                                have q135 := (fun (q132 : Tropic.Cmp q8 q9 q42 q13) => have q133 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q8 q100 q9 _ (Tropic.Mag.plus _ _ _ _ q118 _ q123) _
                                                (@Tropic.Mag.plus q8 q100 q9 _ q124 _ (@Tropic.Mag.weak q8 q100 q9 q9 q42 _ (Tropic.spot_intro q8 q100 3 q42 21 rfl rfl) q13 _ (Tropic.spot_intro q8 q100 8 q13 21 rfl rfl) q132 q99
                                                (Tropic.Mag.rootMark q8 q9)))) :); have q134 := (Tropic.Mag.forceOut _ _ _ q9 _ _ (Tropic.spot_intro q8 q100 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 1 q4 21 rfl rfl) q1 q39 _ q133
                                                (@Tropic.checked q8 q100 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.X.D.small _ true _ true q13 _ (Tropic.X.NF.one q8) q135 :);
                                                have q147 := (fun (q131 : ¬Tropic.Cmp q8 q9 q42 q43) => have q137 := (Tropic.X.D.small q8 true q42 true q43 q52 (Tropic.X.NF.atom q8 q43) q131 :); have q140 := (Tropic.X.D.plus _ _ _ _ _ _
                                                (Tropic.X.D.negate _ _ _ _ _ q136 q127) (Tropic.X.D.negate _ _ _ _ _ q137 q138) q139 :); have q144 := (Tropic.Step.prod_sign q8 q41 q42 q61 rfl false true (Cash.NSARules.nat_nonneg h)
                                                (Tropic.X.D.doneNeg _ _ _ _ _ q140 q60 q143) :); have q145 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q8 true q4 true q61 q72 q73 q144) q88 :);
                                                have q146 := (Tropic.Step.sign_zero _ _ q83 (Tropic.X.D.doneNeg _ _ _ _ _ q145 q82 q92) :); (Tropic.Step.cmp_z q8 q9 q4 q5 q1 q146 :) :); have q148 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q8 q100 3 q42 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 9 q43 21 rfl rfl) (Classical.byContradiction q147) q99 (Tropic.Mag.rootMark q8 q9) :);
                                                have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q118 _ q123) _ (Tropic.Mag.plus _ _ _ _ q124 _ q148) :); have q151 := (fun (q129 : ¬Tropic.Good q8 false false q43) =>
                                                have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q100 q9 _ (Tropic.Mag.ofUnit _ _ q9 _ q101) _ (@Tropic.Mag.weak q8 q100 q9 q9 q43 _
                                                (@Tropic.spot_intro q8 q100 9 q43 21 rfl rfl) q13 _ (Tropic.spot_intro q8 q100 8 q13 21 rfl rfl) kb q129 (Tropic.Mag.rootMark q8 q9))) _ q105 :); have q150 := (Tropic.Mag.forceOut _ _ _ q9 _ _
                                                (Tropic.spot_intro q8 q100 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 1 q4 21 rfl rfl) q1 q39 _ (Tropic.Mag.plus _ _ _ _ q130 _ q149) (@Tropic.checked q8 q100 _ 21 rfl
                                                (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q150 :) :); have q153 := (fun (q128 : Tropic.Cmp q8 q9 q42 q43) => Tropic.Step.cmp_link _ _ _ _ q128 q99 (Classical.byContradiction q151) :);
                                                have q154 := (Tropic.X.D.small q8 true q42 true q43 q52 (Tropic.X.NF.atom q8 q43) q153 :); have q159 := (fun (q125 : ¬Tropic.Cmp q8 q9 q42 q13) =>
                                                have q126 := (Tropic.X.D.small _ true _ true q13 _ (Tropic.X.NF.one q8) q125 :); have q155 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q126 q127)
                                                (Tropic.X.D.negate _ _ _ _ _ q154 q138) q139 :); have q156 := (Tropic.Step.prod_sign q8 q41 q42 q61 rfl false true (Cash.NSARules.nat_nonneg h) (Tropic.X.D.doneNeg _ _ _ _ _ q155 q60 q143) :);
                                                have q157 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q8 true q4 true q61 q72 q73 q156) q88 :); have q158 := (Tropic.Step.sign_zero _ _ q83 (Tropic.X.D.doneNeg _ _ _ _ _ q157 q82 q92) :);
                                                (Tropic.Step.cmp_z q8 q9 q4 q5 q1 q158 :) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q100 3 q42 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 8 q13 21 rfl rfl)
                                                (Classical.byContradiction q159) q99 (Tropic.Mag.rootMark q8 q9) :); have q161 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q118 _ q123) _ (Tropic.Mag.plus _ _ _ _ q124 _ q160) :);
                                                have q163 := (Tropic.Mag.forceOut _ _ _ q9 _ _ (Tropic.spot_intro q8 q100 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q100 1 q4 21 rfl rfl) q1 q39 _
                                                (Tropic.Mag.plus _ _ _ _ q106 _ q161) q162 :); (Tropic.Mag.finish _ _ q163 :)
                                              exact Classical.byContradiction q164))
    (priority U k h) (link c g h (std false)) (link c g h (std true))
    (fun i => F (project z i)) (by exact fun I => plot_fun fun J r x a => Plot.app (lF J) (Plot.app (legal_ieval_const (project z) J) a)) (fun _ => vF _) vol
  have ly : Legal Y := q.lic
  have eq : alarm c g Y h =ₐ[a.d] price (net c g h) F := by
    unfold alarm; (suffices qqq0 : ∀ (i : NSA.Obj.El (Book U J k h)), AlmostEq (Clock.d a) (price (net c g h) fun w => Y i (cell h 0 w)) (price (net c g h) F) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qqi1 qqi2 qqi3 qqi4 _ qqi5 _ qqi6 qqi7 _
                      let qq3 := Book U J k h
                      have qq30 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
                      have qq36 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El qq3) (qq4 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V qq1 :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                        (GermKit.U.standard Type)) (Window U h) qq1 :); have qq7 := (Plot.app (Plot.app (@legal_price G kx C qq1) qq5) qq6 :); have qq8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U qq1 :);
                        have qq10 := (plot_proof (fun (qq9 : NSA.Obj.El qq1.obj) => qqi6) :); have qq11 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app qq7 qq8) (fun (qq9 : NSA.Obj.El qq1.obj) => qqi6) qq10 :); have qq13 := (fun
                        (qq12 : NSA.Obj.El qq1.obj) => @instNonemptyElWindow _ qqi2 h :); have qq14 := (@Plot.app _ _ _ _ _ _ _ _ qq11 qq13 (plot_proof qq13) :); have qq16 := (plot_proof (fun (qq15 : NSA.Obj.El qq1.obj) => qqi1) :);
                        have qq17 := (@Plot.app _ _ _ _ _ _ _ _ qq14 (fun (qq15 : NSA.Obj.El qq1.obj) => qqi1) qq16 :); have qq19 := (plot_proof (fun (qq18 : NSA.Obj.El qq1.obj) => qqi2) :); have qq20 := (@Plot.app _ _ _ _ _ _ _ _ qq17 (fun
                        (qq18 : NSA.Obj.El qq1.obj) => qqi2) qq19 :); have qq21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net (Window U h) U)) (net c g h) qq1 :); have qq34 := (fun (qq22 : Probe) (qq23 : NSA.Obj.El (Arr qq22.obj qq1.obj))
                        (qq24 : NSA.Obj.El qq22.obj → NSA.Obj.El (Window U h)) (qq25 : Plot qq24) => have qq26 := (Plot.app (@legal_ieval_const qq22.obj qq1.obj qq23 qq22) (plot_id qq22) :); have qq27 := (Plot.app (ly qq22) (Plot.app
                        (Plot.asLegal qq4 qq22) qq26) :); have qq29 := (fun (qq28 : NSA.Obj.El qq22.obj) => @cell._proof_1 U h 0 (qq24 qq28) :); have qq31 := (@legal_auto _ _ _ qq30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ)
                        (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) h) 0) qq22 :);
                        have qq32 := (Transfer.Prog.plot_push _ (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) qq31 qq25 :); (@Plot.app _ _ _ _ _ _ _ _ qq27 (fun i => cell h 0 (qq24 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq29 qq32) :) :);
                        have qq35 := (@plot_fun qq1 (fun i => NSA.Obj.El (Window U h)) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn (Window U h)) (fun i x => Flag.instLawSpace) (fun i w => Y
                        (qq2 i) (cell h 0 w)) qq34 :); (Plot.app (Plot.app qq20 qq21) qq35 :)
                      have qq37 := @instNonemptyElWindow _ qqi2 h
                      have qq38 := @legal_fun (NSA.Obj.El qq3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn qq3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => price
                        (net c g h) fun w => Y i (cell h 0 w)) qq36
                      have qq39 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                      have qq40 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qqi3) qq39
                      have qq41 := @instHFiniteWindow _ (@instHFiniteOfTestable _ qqi1) h
                      have qq42 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qqi1) qq41
                      have qq43 := @instHFiniteProdObj _ _ qq40 (@instHFiniteProdObj _ _ (instHFiniteHFin k) qq42)
                      have qq44 := @instHFiniteArr _ _ (instHFiniteHFin (h * (k + 1))) qq43
                      have qq45 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
                      have qq46 := @instNonemptyElProdObj _ _ qqi4 (@instNonemptyElProdObj _ _ qq45 qq45)
                      have qq47 := @instNonemptyElProdObj _ _ qqi5 (@instNonemptyElProdObj _ _ qqi2 qq37)
                      have qq48 := @instNonemptyElArr (HFin (h * (k + 1))) _ (@instNonemptyElProdObj _ _ qq46 qq47)
                      let qq49 := HDist.measure (HDist.unif qq3)
                      have qq50 := @HMeasure.slim_of_testable _ qq49 qqi7
                      have qq51 := @instModMassMeasure qq3 G (HDist.unif qq3)
                      have qq52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El qq3) ravg (instSummatorRElReval qq49) (fun i => price (net c g h) fun w => Y i (cell h 0 w)) qq38
                      have qq53 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq50) (price (net c g h) F) rfl
                      have qq54 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d a) 1
                      have qq55 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq50 qq51 _ (@instSupportSupp qq3 qq49)
                      have qq56 := @Scale.instIsStrictOrderedRingR G
                      have qq57 := @instDisplayRElRexpectOfNat _ G _ qq50
                      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (Clock.d a)) _ _ _ _ qq52 qq53 qq54 qqq0)); intro x
    refine price_near (lF := by exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (ly J_1) (legal_auto x J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × Std.Window ρ.1.1.2 ρ.1.2) (fun ρ =>
      (i : ℕ) × ℕ × Std.Window ρ.1.1.1.2 i) (fun ρ => ⟨ρ.1.1.2, (ρ.1.2, ρ.2)⟩) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Std.Window ρ.1.1.2 ρ.1.2) (legal_auto (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty U) h) 0) J_1) a))) (lA := by exact fun I => lF I) _ _ _ (fun w => ?_) (fun _ => q.within ..) vol
    have u := q.zero x (cell h 0 w) (by rw [priority_cell]; (suffices qqq0 : ∀ {h k : ℕ}, (h - h) * (k + 1) + 0 = 0 from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let qq6 := k + 1
                                                                have qq7 := @instAddHy._proof_1 ℕ instAddNat ((h - h) * qq6) 0
                                                                have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 h qq2) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ h _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ qq2 qq8 qq3 :);
                                                                  have qq10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat h h) _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (h - h) _
                                                                  (fun i => qq2 i - qq2 i) (@Transfer.Prog.models_empty qq1) qq10 :); have qq23 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 k qq4) =>
                                                                  have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ 1 _ (fun i => 1) qq12 (@Transfer.tr_std qq1 ℕ 1) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ qq13 :);
                                                                  have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq6 _ (fun i => qq4 i + 1) qq11 qq14 :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instMulHy._proof_1 ℕ instMulNat (h - h) qq6) _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((h - h) * qq6) _ (fun i =>
                                                                  (qq2 i - qq2 i) * (qq4 i + 1)) (@Transfer.Prog.models_empty qq1) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq17
                                                                  (@Transfer.tr_std qq1 ℕ 0) :); have qq19 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq7 _ qq18) (@Transfer.tr_std qq1 ℕ 0) :); have qq21 := (fun
                                                                  (qq20 : ShelfModel.Sample) => @qqq0 (qq2 qq20) (qq4 qq20) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq19 qq21) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                  (@Transfer.tr_std qq1 Type ℕ) qq23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq25 :)
                                                                exact Transfer.doneClose _ _ qq27); rename_i qqc5 qqc4 qqc3 qqc2 qqc1 _; clear k h g qqc5 qqc4 qqc3 qqc2 qqc1 expands bal large kb small test F lF vF z Y q ly x w; intro h k); simp)
    rwa [project_cell] at u
  unfold price at eq
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6 qqi7 qqi8 qqi9 _
   have qq2 := @instNonemptyElWindow _ qqi2 h
   have qq4 := @Scale.instIsStrictOrderedRingR G
   let qq5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq4 }
   let qq6 := variance F - 100 * edge (net c g h) F
   let qq7 := max qq6 0
   let qq8 := Tropic.Step.zero qq5
   let qq9 := Tropic.Op.sub qq5 qq7 qq8
   let qq10 := alarm c g Y h
   let qq11 := qq10 - 0
   let qq12 := max qq11 0
   let qq13 := Tropic.Step.one qq5
   let qq14 := Tropic.Op.sub qq5 qq7 qq6
   let qq15 := qq10 - (variance F - 100 * edge (net c g h) F)
   let qq16 : (Tropic.Basis qq5) := { base := 21, env := Tropic.fork qq5 4 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq12) fun h => qq13) (Tropic.fork qq5 2 (fun h => qq7) (Tropic.fork qq5 3 (fun h => qq9) fun h => qq14)))
                                        (Tropic.fork qq5 7 (Tropic.fork qq5 5 (fun h => qq6) (Tropic.fork qq5 6 (fun h => qq8) fun h => qq15)) (Tropic.fork qq5 8 (fun h => qq10) (Tropic.fork qq5 9 (fun h => qq11) fun h =>
     Tropic.Op.sub qq5 qq12 qq11))) }
   have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq16 4 qq14 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 5 qq6 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 2 qq7 21 rfl rfl) (Tropic.Op.subRow qq5 qq7 qq6)
   have qq18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq16 3 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 6 qq8 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 2 qq7 21 rfl rfl) (Tropic.Op.subRow qq5 qq7 qq8)
   have qq19 := Tropic.Lin.rzPlus _ _ _ qq17 _ (Tropic.Lin.rzNeg _ _ _ qq18)
   have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq16 9 qq11 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 6 qq8 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 8 qq10 21 rfl rfl) (Tropic.Op.subRow qq5 qq10 qq8)
   have qq21 := Tropic.Lin.rzPlus _ _ _ qq20 _ (@Tropic.Lin.rzNeg qq5 qq16 _ (@Tropic.Lin.radd qq5 qq16 _ _ (@Tropic.spot_intro qq5 qq16 10 _ 21 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq16 9 qq11 21 rfl rfl) qq12 _
     (@Tropic.spot_intro qq5 qq16 0 qq12 21 rfl rfl) (@Tropic.Op.subRow qq5 qq12 qq11)))
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq16 _ (@Tropic.Lin.radd qq5 qq16 qq15 _ (@Tropic.spot_intro qq5 qq16 7 qq15 21 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq16 5 qq6 21 rfl rfl) qq10 _
     (@Tropic.spot_intro qq5 qq16 8 qq10 21 rfl rfl) (@Tropic.Op.subRow qq5 qq10 qq6))) _ qq21
   have qq23 := Tropic.Lin.ofZero _ _ true qq9 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq22)
   let qq26 := Tropic.Step.two qq5
   let qq28 := Scale.res G (hnatCast (Clock.q a))
   have qq30 := @silent _ _ _ _ _ _ _ _ _ _ _ _ _ qqi1 qqi2 qqi3 qqi4 qqi5 qqi6 qqi7 qqi8 qqi9 bal q ex large small test
   have qq31 := @Iff.mp _ (¬Tropic.Cmp qq5 qq28 qq13 qq12) (@Iff.refl _) qq30
   have qq33 := Tropic.Lin.ofGood _ _ false qq7 false _ _ (Tropic.spot_intro qq5 qq16 6 qq8 21 rfl rfl) rfl
   have qq37 := Tropic.checked qq5 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1))) 21 rfl rfl
   have qq50 := @Iff.mp _ (¬Tropic.Cmp qq5 qq28 qq13 qq15) (@Iff.refl _) eq
   have qq51 := Tropic.checked qq5 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have qq56 := Tropic.Lin.ofGood _ _ true qq9 false _ _ (@Tropic.spot_intro qq5 qq16 10 _ 21 rfl rfl) (Tropic.Op.maxX qq5 qq11 qq8)
   have qq67 := Tropic.checked qq5 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have qq69 := fun (qq1 : ¬AlmostLE (Clock.d a) (variance F) (100 * edge (net c g h) F)) => have qq29 := (fun (qq27 : ¬Tropic.Cmp qq5 qq28 qq13 qq7) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq27) :); have qq32 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq29) (Tropic.Step.cmp_z _ _ _ _ qq31) :); have qq39 := (fun (qq25 : ¬Tropic.Cmp qq5 qq26 qq7 qq9) => have qq34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq5 qq16 3 qq9 21 rfl rfl) qq25 :); have qq35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) qq33 (Tropic.Pack.spot (Nat.pow 21 3)) qq34 :); have qq36 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq5 qq16 _ qq7 _ (Tropic.Lin.rzNeg _ _ _ qq18)) _ qq35 :); (Tropic.Lin.finish qq5 qq16 false qq7 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro qq5 qq16 2 qq7 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6))
     (Tropic.Pack.spot (Nat.pow 21 3)))) qq36 0 qq37 qq32 :) :); have qq41 := (fun (qq24 : ¬Tropic.Good qq5 false false qq14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq32 (Tropic.Op.maxComp qq5 qq6 qq8 qq24) :);
     have qq42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq41) :); have qq43 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq5 qq16 4 qq14 21 rfl rfl) qq42 :); have qq44 := (Tropic.Lin.plus _ _ _ _ _ qq23
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) qq43 :); have qq46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq32 :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq16 1 qq13 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 2 qq7 21 rfl rfl) (Classical.byContradiction qq29) (Tropic.Step.cmp_z _ _ _ _ qq31) (Tropic.Mag.rootMark qq5 qq28) :); have qq53 := (fun
     (qq45 : Tropic.Promo qq5 false qq9 qq15) => have qq47 := (Tropic.Step.cmp_link _ qq26 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq45) qq46 :); have qq49 := (Tropic.Mag.plus _ _ _ _ qq48 _ (@Tropic.Mag.plus qq5 qq16 qq28 _
     (@Tropic.Mag.weak qq5 qq16 qq28 qq26 qq7 _ (Tropic.spot_intro qq5 qq16 2 qq7 21 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq16 3 qq9 21 rfl rfl) (Classical.byContradiction qq39) qq32 (@Tropic.Mag.twoMark qq5 qq28)) _
     (@Tropic.Mag.weak qq5 qq16 qq28 qq26 qq9 _ (Tropic.spot_intro qq5 qq16 3 qq9 21 rfl rfl) qq15 _ (Tropic.spot_intro qq5 qq16 7 qq15 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq45) qq46 (@Tropic.Mag.twoMark qq5 qq28))) :);
     have qq52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 7 qq15 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 1 qq13 21 rfl rfl) qq50 qq47 _ qq49 qq51 :); (Tropic.Mag.finish _ _ qq52 :) :);
     have qq54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 7 qq15 21 rfl rfl) qq53 :); have qq62 := (fun (qq59 : Tropic.Good qq5 true true qq9) => have qq60 := (Tropic.Step.sign_zero _ qq9
     (Tropic.Op.maxY qq5 qq6 qq8) qq59 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq32 qq60 :) :); have qq64 := (fun (qq3 : ¬Tropic.Promo qq5 true qq9 qq12) => have qq55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq16 0 qq12 21 rfl rfl) qq3 :); have qq57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) qq55 (Tropic.Pack.spot (Nat.pow 21 10)) qq56 :); have qq58 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 21 7)) qq54 _ qq57 :); (Tropic.Lin.finish qq5 qq16 true qq9 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro qq5 _ 3 qq9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10)))))
     (Tropic.Lin.plus _ _ _ _ _ qq44 _ qq58) 0 (@Tropic.checked qq5 qq16 _ 21 rfl rfl) qq62 :) :); have qq65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq64) :); have qq66 := (Tropic.Mag.plus _ _ _ _ qq48 _
     (@Tropic.Mag.plus qq5 qq16 qq28 _ (@Tropic.Mag.weak qq5 qq16 qq28 qq26 qq7 _ (Tropic.spot_intro qq5 qq16 2 qq7 21 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq16 3 qq9 21 rfl rfl) (Classical.byContradiction qq39) qq32
     (@Tropic.Mag.twoMark qq5 qq28)) _ (@Tropic.Mag.weak qq5 qq16 qq28 qq26 qq9 _ (Tropic.spot_intro qq5 qq16 3 qq9 21 rfl rfl) qq12 _ (Tropic.spot_intro qq5 qq16 0 qq12 21 rfl rfl) qq65 qq46 (@Tropic.Mag.twoMark qq5 qq28))) :);
     have qq68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq16 0 qq12 21 rfl rfl) _ _ (Tropic.spot_intro qq5 qq16 1 qq13 21 rfl rfl) qq31 (Tropic.Step.cmp_link _ qq26 _ _ qq65 qq46) _ qq66 qq67 :);
     (Tropic.Mag.finish _ _ qq68 :)
   exact Classical.byContradiction qq69)

end Zig
end OAI.NumberTheory.EllipticRank.SAM
