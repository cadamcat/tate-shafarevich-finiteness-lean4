-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Cue
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

variable {q : ℕˢ} [G.Small (HFin q)]

abbrev Setlist (q : ℕˢ) (I D : NSA.Obj.{0}) (m : ℕˢ) :=
  HFin q ⟶ᵢ Choir I D m

def stack (M : Setlist q I D m) : Choir I D (q*m) :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) × (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)))
    (fun ρ => Fin ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) * (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → ℕ → (delta% (delta% (delta% ρ.1).1).2) × (((delta% (delta% ρ.1).2) → ℝ) → ℤ)) (fun ρ k => (delta% ρ.2)
    (delta% (DFunLike.coe (Equiv.symm finProdFinEquiv) k).1) (delta% (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) (fun ρ => Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) (Setlist q I D m) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) m) D) I) M) (Choir I D (q * m)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let qq8 := GermKit.U.standard Type
       let qq19 := Arr I (fixed ℝ)
       have qq68 := fun (qq1 : ShelfModel.Stage) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℕ) :); have qq66 := (fun
         (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin q) _ (fun i => Fin (qq2 i)) (@Transfer.Prog.models_empty qq1) qq12 :); have qq64 := (fun (qq4 : ShelfModel.Sample → ℕ)
         (qq5 : NSA.Rep qq1 m qq4) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq14 :);
         have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin m) _ (fun i => Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq15 :); have qq62 := (fun (qq6 : ShelfModel.Sample → Type) (qq7 : NSA.Rep qq1 D qq6) =>
         have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ qq6 (@Transfer.Prog.models_empty qq1) qq7 :); have qq60 := (fun (qq9 : ShelfModel.Sample → Type) (qq10 : NSA.Rep qq1 I qq9) =>
         have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _ qq9 (@Transfer.Prog.models_empty qq1) qq10 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq20
         (@Transfer.tr_std qq1 Type ℝ) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq19 _ (fun i => qq9 i → ℝ)
         (@Transfer.Prog.models_empty qq1) qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℤ) _ (fun i => ℤ) qq23 (@Transfer.tr_std qq1 Type ℤ) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Arr qq19 (fixed ℤ)) _ (fun i => (qq9 i → ℝ) → ℤ) qq18 qq25 :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Play I D) _ (fun i => qq6 i × ((qq9 i → ℝ) → ℤ)) qq17 qq27 :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Arr (fixed ℕ) (Play I D)) _ (fun i => ℕ → qq6 i × ((qq9 i → ℝ) → ℤ)) qq16 qq29 :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Choir I D m) _ (fun i => Fin (qq4 i) → ℕ → qq6 i × ((qq9 i → ℝ) → ℤ)) qq13 qq31 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ qq32 :); have qq58 := (fun (qq34 : Reidx qq1) (qq35 : (i : ShelfModel.Sample) → Fin (qq2 (qq34.run i)) → Fin (qq4 (qq34.run i)) → ℕ → qq6 (qq34.run i) × ((qq9 (qq34.run i) → ℝ) → ℤ))
         (qq36 : NSA.Rep qq34.stage M qq35) => have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq34.run i)) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq3 qq34) :);
         have qq38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => qq4 (qq34.run i)) qq37 (Rep.reidx qq5 qq34) :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ (fun i => qq6 (qq34.run i)) qq38
         (Rep.reidx qq7 qq34) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _ (fun i => qq9 (qq34.run i)) qq39 (Rep.reidx qq10 qq34) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ =>
         Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Setlist q I D m) _ M _ qq35 qq40 qq36 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q m) _ qq38 :);
         have qq43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q * m) _ (fun i => qq2 (qq34.run i) * qq4 (qq34.run i)) (@Transfer.Prog.models_empty qq34.stage) qq42 :); have qq44 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin (q * m)) _ (fun i => Fin (qq2 (qq34.run i) * qq4 (qq34.run i))) (@Transfer.Prog.models_empty qq34.stage) qq44 :);
         have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq34.stage) (@Transfer.tr_std qq34.stage Type ℕ) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) qq8 _ D _ (fun i => qq6 (qq34.run i)) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq7 qq34) :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq19 _ (fun i => qq9 (qq34.run i) → ℝ)
         (@Transfer.Prog.models_empty qq34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq8 _ I _ _ (@Transfer.Prog.models_empty qq34.stage)
         (Rep.reidx qq10 qq34)) (@Transfer.tr_std _ Type ℝ))) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℤ) _ (fun i => ℤ) qq48 (@Transfer.tr_std qq34.stage Type ℤ) :);
         have qq50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Arr qq19 (fixed ℤ)) _ (fun i => (qq9 (qq34.run i) → ℝ) → ℤ) qq47 qq50 :);
         have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Play I D) _ (fun i => qq6 (qq34.run i) × ((qq9 (qq34.run i) → ℝ) → ℤ)) qq46 qq52 :);
         have qq54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Arr (fixed ℕ) (Play I D)) _ (fun i => ℕ → qq6 (qq34.run i) × ((qq9
         (qq34.run i) → ℝ) → ℤ)) qq45 qq54 :); have qq56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq55 :); have qq57 := (@Transfer.Prog.fits qq34.stage
         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) × (Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => Fin (ρ.1.1.1.1.2 * ρ.1.1.1.2) → ℕ → ρ.1.1.2 × ((ρ.1.2 → ℝ) → ℤ)) (fun ρ k => ρ.2 (DFunLike.coe
         (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) (fun ρ => Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))
         (Setlist q I D m) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) (fun ρ => Type) qq8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Type) qq8 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) m) D) I) M) (Choir I D (q * m)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq34.run i)⟩, qq4 (qq34.run i)⟩, qq6 (qq34.run i)⟩, qq9
         (qq34.run i)⟩, qq35 i⟩) qq41 qq56 :); (Transfer.doneBase qq34.stage _ qq57 :) :); (Transfer.discharge _ _ (Setlist q I D m) _ _ qq33 qq58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq60 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq64 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq66 :)
       exact Transfer.doneClose _ _ qq68))

namespace Rig
variable (r : Rig I D c X Z)

open scoped Classical

/-- Residual cut after first n blocks. -/
def pool (U : (Stage X k).Sub) (n : ℕˢ) (M : Setlist q I D m) :=
  U ⊓ ⋀ₕ j, if hval j < n then (r.run k (M j)).ker else ⊤

theorem legal_pool : Legal (r.pool (k:=k) (q:=q) (m:=m)) := by unfold pool; exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2)
                                                                 (legal_auto (Stage X k) J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Sub.legal_meet J_2) (legal_auto (HFin q) J_2)) (plot_proof fun i => ‹Scale.Small G (HFin q)›)) (legal_auto (Stage X k) J_2)) (plot_fun fun J r_4 x a => plot_ite (Transfer.Prog.plot_readProp
  ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) J) a))) (Plot.app
  (Plot.asLegal a_1 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (plot_id J)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J) (legal_auto (Stage X k) J)) (legal_auto (Stage Z m) J)) (Plot.app
  (legal_run r k J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J) (legal_auto (HFin q) J)) (legal_auto (Choir I D m) J)) (Plot.app (Plot.asLegal a_2 J) (Plot.app (legal_ieval_const r_4 J) (plot_id J)))) a))) (legal_auto ⊤ J)))

variable (U : (Stage X k).Sub) (M : Setlist q I D m)

theorem pool_low (n) : r.pool U n M ≤ U := inf_le_left

theorem le_pool (W : (Stage X k).Sub) (n) :
    W ≤ r.pool U n M ↔ W ≤ U ∧ ∀ j, hval j < n → W ≤ (r.run k (M j)).ker := by
  rw [pool,le_inf_iff,Sub.le_meet_iff (hU := by exact fun I_1 => plot_fun fun J r_1 x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                  ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                                                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) J) a))) (legal_auto n J))) (Plot.app
                                                  (Plot.app (Plot.app (Hom.legal_ker J) (legal_auto (Stage X k) J)) (legal_auto (Stage Z m) J)) (Plot.app (legal_run r k J) (Plot.app (legal_ieval_const M J) a))) (legal_auto ⊤ J))]
  refine and_congr_right' (forall_congr' fun j => ?_)
  split <;> simp [*]

theorem pool_zero : r.pool U 0 M = U := by
  apply le_antisymm (r.pool_low ..)
  rw [le_pool]
  exact ⟨le_rfl,fun j h => False.elim (by (suffices qqq0 : ∀ {x20 : ℕ}, ∀ (x21 : Fin x20), (@LT.lt ℕ _ x21.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) → False from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have qq24 := fun (qq1 : ShelfModel.Stage) => have qq22 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq21 := (fun (qq6 : Reidx qq1)
                                                (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i))) (qq8 : NSA.Rep qq6.stage j qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq6.run i))
                                                (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q) _ j _ qq7 qq9 qq8 :);
                                                have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q j) _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (qq7 i).val)
                                                (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq12 (@Transfer.tr_std qq6.stage ℕ 0) :);
                                                have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq13 :); have qq20 := (fun (qq15 : Reidx qq6.stage) (qq16 : ∀ (i : ShelfModel.Sample), (qq7 (qq15.run i)).val < 0) =>
                                                have qq18 := (fun (qq17 : ShelfModel.Sample) => qqq0 _ (qq16 qq17) :); have qq19 := (Transfer.finish _ _ (@Transfer.tr_const qq15.stage False) qq18 :);
                                                (Transfer.doneBase qq15.stage _ qq19 :) :); (Transfer.dischargeProof _ _ _ h _ qq14 qq20 :) :); (Transfer.discharge _ _ (HFin q) _ _ qq5 qq21 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq22 :)
                                              exact Transfer.doneClose _ _ qq24); rename_i qqc0; clear q qqc0 M pool_zero j h; intro q j h); omega)⟩

theorem pool_stable (s : (r.u.pack k).Stable U) (n) :
    (r.u.pack k).Stable (r.pool U n M) := by
  intro a
  rw [le_pool]
  obtain ⟨w,g⟩ := (r.le_pool U M _ n).mp le_rfl
  exact ⟨(Hom.image_mono _ w).trans (s a), fun j h =>
    (Hom.image_mono _ (g j h)).trans ((r.run_lock _).ker a)⟩

theorem pool_congr {M N : Setlist q I D m} {n} (e : ∀ j, hval j < n → M j = N j) :
    r.pool U n M = r.pool U n N := by
  unfold pool; congr 2
  funext j; split
  · rw [e j ‹_›]
  · rfl

theorem pool_step (j) :
    r.pool U (hval j + 1) M = r.pool U (hval j) M ⊓ (r.run k (M j)).ker := by
  apply eq_of_forall_le_iff; intro W
  rw [le_pool, le_inf_iff, le_pool, and_assoc]
  simp [show ∀ i : HFin q, hval i < hval j + 1 ↔ hval i < hval j ∨ i = j by (suffices qqq0 : ∀ {x20 : ℕ}, ∀ (x21 : Fin x20), ∀ (i : Fin x20), @Iff (@LT.lt ℕ _ i.val (@HAdd.hAdd ℕ ℕ ℕ _ x21.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
                                                                               (i.val < x21.val ∨ i = x21) from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                have qq37 := fun (qq1 : ShelfModel.Stage) => have qq35 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) =>
                                                                                  have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _
                                                                                  (fun ρ => Fin ρ.2) _ _ qq4 :); have qq34 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i))) (qq8 : NSA.Rep qq6.stage j qq7) =>
                                                                                  have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage)
                                                                                  (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq9 :); have qq29 := (fun (qq11 : NSA.Obj.El (HFin q))
                                                                                  (qq12 : Reidx qq6.stage) (qq13 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run (qq12.run i)))) (qq14 : NSA.Rep qq12.stage qq11 qq13) =>
                                                                                  have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq6.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage)
                                                                                  (Rep.reidx (Rep.reidx qq3 qq6) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q) _ qq11 _ qq13 qq15 qq14 :);
                                                                                  have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q qq11) _ qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                                  (hval qq11) _ (fun i => (qq13 i).val) (@Transfer.Prog.models_empty qq12.stage) qq17 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q j) _
                                                                                  (@Transfer.Prog.models_push _ _ _ _ _ j _ _ qq15 (@Rep.reidx _ _ _ j qq7 qq8 qq12)) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                                  (hval j) _ (fun i => (qq7 (qq12.run i)).val) (@Transfer.Prog.models_empty qq12.stage) qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                  (fixed ℕ) _ 1 _ (fun i => 1) qq20 (@Transfer.tr_std qq12.stage ℕ 1) :); have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                                                                  (hval j) 1) _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j + 1) _ (fun i => (qq7 (qq12.run i)).val + 1) qq18 qq22 :);
                                                                                  have qq24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq23 :); have qq25 := (Transfer.tr_eq _ _ _ _ _ _ qq14 (Rep.reidx qq8 qq12) :);
                                                                                  have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (qq7 (qq12.run i)).val) qq18 qq19 :);
                                                                                  have qq27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq26 :); (Transfer.tr_iff _ _ _ _ qq24 (Transfer.tr_or _ _ _ _ qq27 qq25) :) :);
                                                                                  have qq30 := (@Transfer.tr_all qq6.stage (HFin q) (fun i => Fin (qq2 (qq6.run i))) (fun i => hval i < hval j + 1 ↔ hval i < hval j ∨ i = j) (fun i i_1 =>
                                                                                  i_1.val < (qq7 i).val + 1 ↔ i_1.val < (qq7 i).val ∨ i_1 = qq7 i) qq10 qq29 :); have qq32 := (fun (qq31 : ShelfModel.Sample) => @qqq0 (qq2 (qq6.run qq31))
                                                                                  (qq7 qq31) :); (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq30 qq32) :) :); (Transfer.discharge _ _ (HFin q) _ _ qq5 qq34 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq35 :)
                                                                                exact Transfer.doneClose _ _ qq37); rename_i qqc0; clear q qqc0 M pool_step j; intro q j); omega,
    or_imp,forall_and]

variable [G.Small (HFin (q*m))]

theorem to_pool : U ⊓ (r.run k (stack M)).ker ≤ r.pool U q M := by
  rw [le_pool]
  refine ⟨inf_le_left,fun j _ => inf_le_right.trans ?_⟩
  refine Sub.le_iff.mpr fun x h => ?_
  rw [Hom.mem_ker] at h ⊢
  ext t
  obtain ⟨v,e⟩ : ∃ v, stack M v = M j t := by
    (suffices qqq0 : ∀ {q m : ℕ} {D I : Type} (M : Fin q → Fin m → ℕ → D × ((I → ℝ) → ℤ)) (j : Fin q) (t : Fin m), ∃ v, (fun k => M (DFunLike.coe (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe
       (Equiv.symm finProdFinEquiv) k).2) v = M j t from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq8 := GermKit.U.standard Type
        let qq19 := Arr I (fixed ℝ)
        let qq26 := Arr qq19 (fixed ℤ)
        let qq31 := Arr (fixed ℕ) (Play I D)
        let qq34 := Choir I D m
        let qq40 := Setlist q I D m
        let qq59 := HFin (q * m)
        have qq143 := fun (qq82 : ShelfModel.Stage) => have qq97 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq82) (@Transfer.tr_std qq82 Type ℕ) :); have qq141 := (fun
          (qq83 : ShelfModel.Sample → ℕ) (qq84 : NSA.Rep qq82 q qq83) => have qq91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq83 (@Transfer.Prog.models_empty qq82) qq84 :); have qq92 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ qq91 :); have qq93 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin q) _ (fun i => Fin (qq83 i)) (@Transfer.Prog.models_empty qq82) qq92 :); have qq139 := (fun (qq85 : ShelfModel.Sample → ℕ)
          (qq86 : NSA.Rep qq82 m qq85) => have qq94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ qq85 (@Transfer.Prog.models_empty qq82) qq86 :); have qq95 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq94 :);
          have qq96 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin m) _ (fun i => Fin (qq85 i)) (@Transfer.Prog.models_empty qq82) qq95 :); have qq137 := (fun (qq87 : ShelfModel.Sample → Type) (qq88 : NSA.Rep qq82 D qq87) =>
          have qq98 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ qq87 (@Transfer.Prog.models_empty qq82) qq88 :); have qq135 := (fun (qq89 : ShelfModel.Sample → Type) (qq90 : NSA.Rep qq82 I qq89) =>
          have qq99 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _ qq89 (@Transfer.Prog.models_empty qq82) qq90 :); have qq100 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq99
          (@Transfer.tr_std qq82 Type ℝ) :); have qq101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq100 :); have qq102 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq19 _ (fun i => qq89 i → ℝ)
          (@Transfer.Prog.models_empty qq82) qq101 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℤ) _ (fun i => ℤ) qq102 (@Transfer.tr_std qq82 Type ℤ) :); have qq104 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq103 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq26 _ (fun i => (qq89 i → ℝ) → ℤ) qq98 qq104 :); have qq106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq105 :);
          have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Play I D) _ (fun i => qq87 i × ((qq89 i → ℝ) → ℤ)) qq97 qq106 :); have qq108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq107 :);
          have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq31 _ (fun i => ℕ → qq87 i × ((qq89 i → ℝ) → ℤ)) qq96 qq108 :); have qq110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq109 :);
          have qq111 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq34 _ (fun i => Fin (qq85 i) → ℕ → qq87 i × ((qq89 i → ℝ) → ℤ)) qq93 qq110 :); have qq112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq111 :);
          have qq134 := (fun (qq113 : Reidx qq82) (qq114 : (i : ShelfModel.Sample) → Fin (qq83 (qq113.run i)) → Fin (qq85 (qq113.run i)) → ℕ → qq87 (qq113.run i) × ((qq89 (qq113.run i) → ℝ) → ℤ)) (qq115 : NSA.Rep qq113.stage M qq114) =>
          have qq116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq83 (qq113.run i)) (@Transfer.Prog.models_empty qq113.stage) (Rep.reidx qq84 qq113) :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ m _ (fun i => qq85 (qq113.run i)) qq116 (Rep.reidx qq86 qq113) :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ (fun i => qq87 (qq113.run i)) qq117 (Rep.reidx qq88 qq113) :);
          have qq119 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _ (fun i => qq89 (qq113.run i)) qq118 (Rep.reidx qq90 qq113) :); have qq120 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) qq40 _ M _ qq114 qq119 qq115 :); have qq121 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq59 _ (fun i => Fin (qq83 (qq113.run i) * qq85 (qq113.run i)))
          (@Transfer.Prog.models_empty qq113.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq113.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat q m) _ qq117))) :); have qq122 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq113.stage) (@Transfer.tr_std qq113.stage Type ℕ) :);
          have qq123 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ (fun i => qq87 (qq113.run i)) (@Transfer.Prog.models_empty qq113.stage) (Rep.reidx qq88 qq113) :); have qq124 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ qq19 _ (fun i => qq89 (qq113.run i) → ℝ) (@Transfer.Prog.models_empty qq113.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq8 _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ qq8 _ I _ _ (@Transfer.Prog.models_empty qq113.stage) (Rep.reidx qq90 qq113)) (@Transfer.tr_std _ Type ℝ))) :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℤ) _ (fun i => ℤ) qq124
          (@Transfer.tr_std qq113.stage Type ℤ) :); have qq126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq125 :); have qq127 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq26 _ (fun i => (qq89
          (qq113.run i) → ℝ) → ℤ) qq123 qq126 :); have qq128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq127 :); have qq129 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Play I D) _ (fun i => qq87
          (qq113.run i) × ((qq89 (qq113.run i) → ℝ) → ℤ)) qq122 qq128 :); have qq130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq129 :); have qq131 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq31 _ (fun i =>
          ℕ → qq87 (qq113.run i) × ((qq89 (qq113.run i) → ℝ) → ℤ)) qq121 qq130 :); have qq132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq131 :); have qq133 := (@Transfer.Prog.fits qq113.stage
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) × (Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => Fin (ρ.1.1.1.1.2 * ρ.1.1.1.2) → ℕ → ρ.1.1.2 × ((ρ.1.2 → ℝ) → ℤ)) (fun ρ k => ρ.2 (DFunLike.coe
          (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) (fun ρ =>
          Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) qq40 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) (fun ρ => Type) qq8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Type) qq8
          (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) m) D) I) M) (Choir I D (q * m)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq83 (qq113.run i)⟩, qq85
          (qq113.run i)⟩, qq87 (qq113.run i)⟩, qq89 (qq113.run i)⟩, qq114 i⟩) qq120 qq132 :); (Transfer.doneBase qq113.stage _ qq133 :) :); (Transfer.discharge _ _ qq40 _ _ qq112 qq134 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std qq82 (Type 1) Type) qq135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq82 (Type 1) Type) qq137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq82 Type ℕ) qq139 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq82 Type ℕ) qq141 :)
        have qq184 := fun (qq1 : ShelfModel.Stage) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type ℕ) :); have qq182 := (fun
          (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin q) _ (fun i => Fin (qq2 i)) (@Transfer.Prog.models_empty qq1) qq12 :); have qq180 := (fun (qq4 : ShelfModel.Sample → ℕ)
          (qq5 : NSA.Rep qq1 m qq4) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq14 :);
          have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin m) _ (fun i => Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq15 :); have qq178 := (fun (qq6 : ShelfModel.Sample → Type) (qq7 : NSA.Rep qq1 D qq6) =>
          have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ qq6 (@Transfer.Prog.models_empty qq1) qq7 :); have qq176 := (fun (qq9 : ShelfModel.Sample → Type) (qq10 : NSA.Rep qq1 I qq9) =>
          have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _ qq9 (@Transfer.Prog.models_empty qq1) qq10 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq20
          (@Transfer.tr_std qq1 Type ℝ) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq19 _ (fun i => qq9 i → ℝ)
          (@Transfer.Prog.models_empty qq1) qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℤ) _ (fun i => ℤ) qq23 (@Transfer.tr_std qq1 Type ℤ) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq24 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq26 _ (fun i => (qq9 i → ℝ) → ℤ) qq18 qq25 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq27 :);
          have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (Play I D) _ (fun i => qq6 i × ((qq9 i → ℝ) → ℤ)) qq17 qq28 :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq29 :);
          have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq31 _ (fun i => ℕ → qq6 i × ((qq9 i → ℝ) → ℤ)) qq16 qq30 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq32 :);
          have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq34 _ (fun i => Fin (qq4 i) → ℕ → qq6 i × ((qq9 i → ℝ) → ℤ)) qq13 qq33 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq35 :);
          have qq175 := (fun (qq37 : Reidx qq1) (qq38 : (i : ShelfModel.Sample) → Fin (qq2 (qq37.run i)) → Fin (qq4 (qq37.run i)) → ℕ → qq6 (qq37.run i) × ((qq9 (qq37.run i) → ℝ) → ℤ)) (qq39 : NSA.Rep qq37.stage M qq38) =>
          have qq41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq37.run i)) (@Transfer.Prog.models_empty qq37.stage) (Rep.reidx qq3 qq37) :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ qq41 :); have qq174 := (fun (qq43 : Reidx qq37.stage) (qq44 : (i : ShelfModel.Sample) → Fin (qq2 (qq37.run (qq43.run i)))) (qq45 : NSA.Rep qq43.stage j qq44) => have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ m _ (fun i => qq4 (qq37.run (qq43.run i))) (@Transfer.Prog.models_empty qq43.stage) (Rep.reidx (Rep.reidx qq5 qq37) qq43) :); have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq46 :);
          have qq173 := (fun (qq48 : Reidx qq43.stage) (qq49 : (i : ShelfModel.Sample) → Fin (qq4 (qq37.run (qq43.run (qq48.run i))))) (qq50 : NSA.Rep qq48.stage t qq49) => have qq51 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq3 qq37) qq43) qq48 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq37.run (qq43.run (qq48.run i)))) (@Transfer.Prog.models_empty qq48.stage) qq51 :); have qq53 := (Rep.reidx
          (Rep.reidx (Rep.reidx qq5 qq37) qq43) qq48 :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => qq4 (qq37.run (qq43.run (qq48.run i)))) qq52 qq53 :); have qq55 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat q m) _ qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q * m) _ (fun i => qq2 (qq37.run (qq43.run (qq48.run i))) * qq4 (qq37.run (qq43.run (qq48.run i))))
          (@Transfer.Prog.models_empty qq48.stage) qq55 :); have qq57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq56 :); have qq68 := (Rep.reidx (Rep.reidx (Rep.reidx qq7 qq37) qq43) qq48 :); have qq70 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq10 qq37) qq43) qq48 :); have qq166 := (fun (qq58 : NSA.Obj.El qq59) (qq60 : Reidx qq48.stage) (qq61 : (i : ShelfModel.Sample) → Fin (qq2 (qq37.run (qq43.run (qq48.run (qq60.run i)))) * qq4 (qq37.run (qq43.run
          (qq48.run (qq60.run i)))))) (qq62 : NSA.Rep qq60.stage qq58 qq61) => have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q _ _ (@Transfer.Prog.models_empty qq60.stage) (@Rep.reidx _ _ _ q _ qq51 qq60)) (@Rep.reidx _ _ _ m _ qq53 qq60)) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q * m) _ (fun i => qq2
          (qq37.run (qq43.run (qq48.run (qq60.run i)))) * qq4 (qq37.run (qq43.run (qq48.run (qq60.run i))))) (@Transfer.Prog.models_empty qq60.stage) qq63 :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq64 :);
          have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq59 _ (fun i => Fin (qq2 (qq37.run (qq43.run (qq48.run (qq60.run i)))) * qq4 (qq37.run (qq43.run (qq48.run (qq60.run i))))))
          (@Transfer.Prog.models_empty qq60.stage) qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty qq60.stage) (@Transfer.tr_std qq60.stage Type ℕ) :);
          have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ (fun i => qq6 (qq37.run (qq43.run (qq48.run (qq60.run i))))) (@Transfer.Prog.models_empty qq60.stage) (Rep.reidx qq68 qq60) :);
          have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _ (fun i => qq9 (qq37.run (qq43.run (qq48.run (qq60.run i))))) (@Transfer.Prog.models_empty qq60.stage) (Rep.reidx qq70 qq60) :);
          have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (fixed ℝ) _ (fun i => ℝ) qq71 (@Transfer.tr_std qq60.stage Type ℝ) :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq72 :);
          have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq19 _ (fun i => qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) (@Transfer.Prog.models_empty qq60.stage) qq73 :); have qq75 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq8 _ (fixed ℤ) _ (fun i => ℤ) qq74 (@Transfer.tr_std qq60.stage Type ℤ) :); have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq8 _ qq26 _ (fun i => (qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) → ℤ) qq69 qq76 :); have qq78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq77 :); have qq79 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq8 _ (Play I D) _ (fun i => qq6 (qq37.run (qq43.run (qq48.run (qq60.run i)))) × ((qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) → ℤ)) qq67 qq78 :); have qq80 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ qq79 :); have qq81 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq31 _ (fun i => ℕ → qq6 (qq37.run (qq43.run (qq48.run (qq60.run i)))) × ((qq9 (qq37.run (qq43.run (qq48.run
          (qq60.run i)))) → ℝ) → ℤ)) qq66 qq80 :); have qq144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq37.run (qq43.run (qq48.run (qq60.run i))))) (@Transfer.Prog.models_empty qq60.stage)
          (Rep.reidx qq51 qq60) :); have qq145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => qq4 (qq37.run (qq43.run (qq48.run (qq60.run i))))) qq144 (Rep.reidx qq53 qq60) :);
          have qq146 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ D _ (fun i => qq6 (qq37.run (qq43.run (qq48.run (qq60.run i))))) qq145 (Rep.reidx qq68 qq60) :); have qq147 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ I _
          (fun i => qq9 (qq37.run (qq43.run (qq48.run (qq60.run i))))) qq146 (Rep.reidx qq70 qq60) :); have qq148 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) qq40 _ M _ (fun i => qq38
          (qq43.run (qq48.run (qq60.run i)))) qq147 (@Rep.reidx _ qq40 _ M _ (@Rep.reidx _ qq40 _ M _ (@Rep.reidx _ qq40 _ M qq38 qq39 qq43) qq48) qq60) :); have qq149 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ qq143) _ qq148 :); have qq150 := (@Transfer.Prog.models_push qq60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq59 qq31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty qq59) qq31) (stack M) (fun i => ⟨⟨PUnit.unit, Fin (qq2 (qq37.run (qq43.run (qq48.run (qq60.run i)))) * qq4 (qq37.run (qq43.run (qq48.run
          (qq60.run i)))))⟩, ℕ → qq6 (qq37.run (qq43.run (qq48.run (qq60.run i)))) × ((qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) → ℤ)⟩) (fun i k => qq38 (qq43.run (qq48.run (qq60.run i))) (DFunLike.coe
          (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2) qq81 qq149 :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq59 _ qq58 _ qq61 qq150 qq62 :);
          have qq152 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq59 qq31 (stack M) qq58) _ qq151 :); have qq153 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin m) _ (fun i => Fin (qq4 (qq37.run (qq43.run (qq48.run
          (qq60.run i)))))) (@Transfer.Prog.models_empty qq60.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty qq60.stage) (Rep.reidx qq53 qq60))) :);
          have qq154 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq31 _ (fun i => ℕ → qq6 (qq37.run (qq43.run (qq48.run (qq60.run i)))) × ((qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) → ℤ)) qq153 qq80 :);
          have qq155 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ (HFin q) _ (fun i => Fin (qq2 (qq37.run (qq43.run (qq48.run (qq60.run i)))))) (@Transfer.Prog.models_empty qq60.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ qq144) :); have qq156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq154 :); have qq157 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ qq34 _ (fun i => Fin (qq4
          (qq37.run (qq43.run (qq48.run (qq60.run i))))) → ℕ → qq6 (qq37.run (qq43.run (qq48.run (qq60.run i)))) × ((qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) → ℤ)) qq155 qq156 :); have qq158 := (Rep.reidx
          (@Rep.reidx _ qq40 _ M _ (@Rep.reidx _ qq40 _ M qq38 qq39 qq43) qq48) qq60 :); have qq159 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin q) qq34) _ M _ (fun i => qq38 (qq43.run (qq48.run
          (qq60.run i)))) qq157 qq158 :); have qq160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin q) _ j _ (fun i => qq44 (qq48.run (qq60.run i))) qq159 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j qq44 qq45 qq48) qq60) :);
          have qq161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin q) qq34 M j) _ qq160 :); have qq162 := (@Transfer.Prog.models_push qq60.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin m) qq31)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq8 Transfer.Prog.empty (HFin m)) qq31) (ieval M j) (fun i => ⟨⟨PUnit.unit, Fin (qq4 (qq37.run (qq43.run (qq48.run
          (qq60.run i)))))⟩, ℕ → qq6 (qq37.run (qq43.run (qq48.run (qq60.run i)))) × ((qq9 (qq37.run (qq43.run (qq48.run (qq60.run i)))) → ℝ) → ℤ)⟩) (fun i => qq38 (qq43.run (qq48.run (qq60.run i))) (qq44 (qq48.run
          (qq60.run i)))) qq154 qq161 :); have qq163 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin m) _ t _ (fun i => qq49 (qq60.run i)) qq162 (@Rep.reidx _ _ _ t qq49 qq50 qq60) :);
          have qq164 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin m) qq31 (ieval M j) t) _ qq163 :); (Transfer.tr_eq _ _ (ieval (stack M) qq58) (ieval (ieval M j) t) _ _ qq152 qq164 :) :);
          have qq167 := (@Transfer.tr_ex qq48.stage qq59 (fun i => Fin (qq2 (qq37.run (qq43.run (qq48.run i))) * qq4 (qq37.run (qq43.run (qq48.run i))))) (fun v => ieval (stack M) v = ieval (ieval M j) t) (fun i v => qq38 (qq43.run
          (qq48.run i)) (DFunLike.coe (Equiv.symm finProdFinEquiv) v).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) v).2 = qq38 (qq43.run (qq48.run i)) (qq44 (qq48.run i)) (qq49 i)) qq57 qq166 :);
          have qq171 : (∀ (qq168 : ShelfModel.Sample), ∃ v, (fun k => qq38 (qq43.run (qq48.run qq168)) (DFunLike.coe (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2) v = qq38 (qq43.run (qq48.run qq168))
            (qq44 (qq48.run qq168)) (qq49 qq168)) := (fun (qq168 : ShelfModel.Sample) => let qq169 := (qq37.run (qq43.run (qq48.run qq168)) :); (@qqq0 (qq2 qq169) (qq4 qq169) (qq6 qq169) (qq9 qq169) (qq38 (qq43.run (qq48.run qq168))) (qq44
          (qq48.run qq168)) (qq49 qq168) :) :); (Transfer.doneBase qq48.stage _ (Transfer.finish _ _ qq167 qq171) :) :); (Transfer.discharge _ _ (HFin m) _ _ qq47 qq173 :) :); (Transfer.discharge _ _ (HFin q) _ _ qq42 qq174 :) :);
          (Transfer.discharge _ _ qq40 _ _ qq36 qq175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq178 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq182 :)
        exact Transfer.doneClose _ _ qq184); rename_i qqc4 _ qqc2 qqc1 qqc0; clear I D m qqc4 q qqc2 r M qqc1 to_pool j qqc0 h t; intro q m D I M j t); exact ⟨finProdFinEquiv (j,t),by simp⟩
  have a := congrArg (fun y => El.eval y v) h
  exact Eq.mpr
          (id
            (congr
              (congrArg Eq
                (Hom.eval_pi (id fun I => plot_fun fun J r x a => legal_auto Z J)
                  (id fun I_1 =>
                    plot_fun fun J r_1 x a =>
                      Plot.app
                        (Plot.app
                          (Plot.app
                            (Plot.app (Plot.app (Hom.legal_copi J) (legal_auto (HFin k) J))
                              (plot_proof fun i => ‹Scale.Small G (HFin k)›))
                            (legal_auto Z J))
                          (plot_fun fun J_1 r x a => legal_auto X J_1))
                        (plot_fun fun J_1 r_2 x_1 a_1 =>
                          Plot.app (legal_eval r J_1)
                            (Plot.app
                              (Plot.app
                                (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (fixed ℕ) J_1))
                                  (legal_auto (Play I D) J_1))
                                (Plot.app (legal_ieval_const (ieval M j) J_1)
                                  (Plot.app (Plot.asLegal a J_1)
                                    (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))
                              (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
                                (fun ρ => ↑ρ.2)
                                (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                  (legal_auto
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                      k)
                                    J_1)
                                  a_1)))))))
              (El.eval_zero t)))
          (Eq.mp
            (congr
              (congrArg Eq
                (Eq.trans
                  (Hom.eval_pi (id fun I => plot_fun fun J r x a => legal_auto Z J)
                    (id fun I_1 =>
                      plot_fun fun J r_1 x a =>
                        Plot.app
                          (Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (Hom.legal_copi J) (legal_auto (HFin k) J))
                                (plot_proof fun i => ‹Scale.Small G (HFin k)›))
                              (legal_auto Z J))
                            (plot_fun fun J_1 r x a => legal_auto X J_1))
                          (plot_fun fun J_1 r_2 x_1 a_1 =>
                            Plot.app (legal_eval r J_1)
                              (Plot.app
                                (Plot.app
                                  (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (fixed ℕ) J_1))
                                    (legal_auto (Play I D) J_1))
                                  (Plot.app (legal_ieval_const (stack M) J_1)
                                    (Plot.app (Plot.asLegal a J_1)
                                      (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))
                                (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
                                  (fun ρ => ↑ρ.2)
                                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                    (legal_auto
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ)
                                        Transfer.Prog.empty k)
                                      J_1)
                                    a_1))))))
                  (congrFun'
                    (congrFun
                      (congrArg Hom.apply
                        (congrArg Hom.copi
                          (funext fun j_1 => congrArg (eval r) (congrFun' (congrArg ieval e) (hval j_1)))))
                      ⊤)
                    x)))
              (El.eval_zero v))
            a)

theorem pool_income (i) :
    stock U i - stock (r.pool U q M) i ≤ ((r.run k (stack M)).image U).dim := by
  rw [stock,stock,sub_le_iff_le_add',
    ←(r.run k (stack M)).dim_inf_ker_add_image (left X i ⊓ U),inf_assoc]
  exact add_le_add (Sub.dim_mono (inf_le_inf le_rfl (r.to_pool ..)))
    (Sub.dim_mono (Hom.image_mono _ inf_le_right))

end Rig

variable [G.Small (HFin (q*m))]
variable [Testable A] [Nonempty A]

set_option maxHeartbeats 4000000 in
/-- Telescope heat inequalities via stock at index cooled for number
of remaining rows. Then `pool_income` and `band_bound` to get payout. -/
theorem tally {p : ℝˢ} (l : 0 ≤ p) (u : p ≤ 1) (qm : G.res q ≼ₐ[c.d] 1)
    (r : Rig I D c X Z) (R : A ⟶ᵢ Setlist q I D m)
    (T : A ⟶ᵢ Choir I D (q*m)) (eq : ∀ a, T a = stack (R a))
    (b : G.R)
    (step : ∀ U : (Stage X k).Sub, (r.u.pack k).Stable U →
      ∀ (j : HFin q) (i : Stop k),
      ravg (fun a => stock (r.pool U (hval j+1) (R a)) i -
        rexpect (cool p m i) (stock (r.pool U (hval j) (R a)))) ≤ₐ[c.d] b) :
    Cue r k T p (G.res q * b) := by
  intro U s i
  let v (n : ℕˢ) :=
    ravg fun a => rexpect (cool p ((q-n)*m) i) (stock (r.pool U n (R a)))
  have lv : Legal v := by unfold v; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto A J)) (plot_proof fun i => ‹Testable A›)) (plot_proof fun i =>
                            instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El A)›)) (plot_fun fun J_1 r_2 x_1 a_1 => plot_reval (legal_auto (Stop k) J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × FProb ρ.2)
    (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (Stop k)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))) (legal_auto m J_1)))) (legal_auto i J_1)))))
    (Plot.app (legal_stock J_1) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r J_1) (legal_auto U J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) (Plot.app (legal_ieval_const R J_1) a_1))))
  have cost (j : HFin q) : v (hval j+1) - v (hval j) ≤ₐ[c.d] b := by
    unfold v
    have e : (q-hval j)*m = (q-(hval j+1))*m + m := by
      (suffices qqq0 : ∀ {x35 : ℕ}, ∀ (x36 : Fin x35), ∀ {x37 : ℕ}, @Eq ℕ ((x35 - x36.val) * x37) (@HAdd.hAdd ℕ ℕ ℕ _ (@HMul.hMul ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x35 (@HAdd.hAdd ℕ ℕ ℕ _ x36.val (@OfNat.ofNat ℕ
         (nat_lit 1) One.toOfNat1))) x37) x37) from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq19 := q - (hval j + 1)
          have qq37 := fun (qq1 : ShelfModel.Stage) => have qq35 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2
            (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq34 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i)))
            (qq8 : NSA.Rep qq6.stage j qq7) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :);
            have qq12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q) _ j _ qq7 qq11 qq8 :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q j) _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (hval j) _ (fun i => (qq7 i).val) qq11 qq13 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q (hval j)) _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (q - hval j) _ (fun i => qq2 (qq6.run i) - (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq15 :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _
            (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq6.stage) qq13) (@Transfer.tr_std _ ℕ _)) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (hval j + 1) _ (fun i => (qq7 i).val + 1) qq11 qq20 :); have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q (hval j + 1)) _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ =>
            ℕ) (fixed ℕ) _ qq19 _ (fun i => qq2 (qq6.run i) - ((qq7 i).val + 1)) (@Transfer.Prog.models_empty qq6.stage) qq22 :); have qq32 := (fun (qq9 : ShelfModel.Sample → ℕ) (qq10 : NSA.Rep qq6.stage m qq9) =>
            have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ qq9 qq16 qq10 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (q - hval j) m) _ qq17 :);
            have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ qq9 qq23 qq10 :); have qq25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat qq19 m) _ qq24 :);
            have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq19 * m) _ (fun i => (qq2 (qq6.run i) - ((qq7 i).val + 1)) * qq9 i) (@Transfer.Prog.models_empty qq6.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ m _ qq9 qq26 qq10 :); have qq28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (qq19 * m) m) _ qq27 :); have qq30 := (fun (qq29 : ShelfModel.Sample) => @qqq0 (qq2 (qq6.run qq29))
            (qq7 qq29) (qq9 qq29) :); have qq31 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq18 qq28) qq30 :); (Transfer.doneBase qq6.stage _ qq31 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std qq6.stage Type ℕ) qq32 :) :); (Transfer.discharge _ _ (HFin q) _ _ qq5 qq34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq35 :)
          exact Transfer.doneClose _ _ qq37); rename_i qqc5 _ qqc3 qqc2 _ _; clear m qqc5 q qqc3 qqc2 tally qm R T eq step v lv j; intro q j m); rw [show q-j.val=q-(j.val+1)+1 by omega, add_mul,one_mul]
    let h t a := stock (r.pool U (hval j + 1) (R a)) t -
        rexpect (cool p m t) (stock (r.pool U (hval j) (R a)))
    have lh : Legal h := by unfold h; exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (legal_stock J_1) (Plot.app (Plot.app (Plot.app
                              (Rig.legal_pool r J_1) (legal_auto U J_1)) (legal_auto (hval j + 1) J_1)) (Plot.app (legal_ieval_const R J_1) a_1))) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))
                              (plot_reval (legal_auto (Stop k) J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
      (fun ρ => FProb ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1))
      (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (legal_auto (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) m) J_1) (Plot.app
      (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))))) (Plot.app (legal_stock J_1) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r J_1) (legal_auto U J_1)) (legal_auto (hval j) J_1)) (Plot.app
      (legal_ieval_const R J_1) a_1))))
    have g : rexpect (cool p ((q-(hval j+1))*m) i) (fun t => ravg (h t)) ≤ₐ[c.d] b := by
      (suffices qqq0 : ∀ (i : NSA.Obj.El (Stop k)), AlmostLE (Clock.d c) (ravg (h i)) b from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qqi1 _ _ qqi2 qqi3
          have qq14 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Stop k)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) A qq1 :); have qq6 := (plot_proof (fun
            (qq5 : NSA.Obj.El qq1.obj) => qqi2) :); have qq7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G qq1) qq4) (fun (qq5 : NSA.Obj.El qq1.obj) => qqi2) qq6 :); have qq9 := (fun (qq8 : NSA.Obj.El qq1.obj) =>
            @instHFiniteOfTestable _ qqi2 :); have qq10 := (@Plot.app _ _ _ _ _ _ _ _ qq7 qq9 (plot_proof qq9) :); have qq12 := (plot_proof (fun (qq11 : NSA.Obj.El qq1.obj) => qqi3) :); have qq13 := (@Plot.app _ _ _ _ _ _ _ _ qq10 (fun
            (qq11 : NSA.Obj.El qq1.obj) => qqi3) qq12 :); (Plot.app qq13 (Plot.app (lh qq1) qq3) :)
          have qq15 := @instHFiniteOfTestable _ qqi2
          have qq16 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg
            (h i)) qq14
          let qq17 := cool p ((q - (hval j + 1)) * m) i
          let qq18 : ((NSA.Obj.El (Stop k) → Scale.R G) → Scale.R G) := rexpect qq17
          let qq19 := HDist.measure qq17
          have qq20 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qqi1)
          have qq21 := @HMeasure.slim_of_testable _ qq19 qq20
          have qq22 := @instModMassMeasure (Stop k) G qq17
          have qq23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) qq18 (instSummatorRElReval qq19) (fun i => ravg (h i)) qq16
          have qq24 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq21) b rfl
          have qq25 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
          have qq26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq21 qq22 _ (@instSupportSupp (Stop k) qq19)
          have qq27 := @Scale.instIsStrictOrderedRingR G
          have qq28 := @instDisplayRElRexpectOfNat _ G _ qq21
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay qq18 false (Clock.d c)) _ _ _ _ qq23 qq24 qq25 qqq0)); intro; exact step U s j _
    unfold ravg rexpect at g; rw [reval_comm _ _ lh] at g
    apply AlmostLE.trans _ g
    (suffices qqq0 : ∀ (i_1 : NSA.Obj.El A), AlmostLE (Clock.d c) (rexpect (cool p ((q - (hval j + 1)) * m) i) (stock (Rig.pool r U (hval j + 1) (ieval R i_1))) - rexpect (cool p ((q - hval j) * m) i) (stock (Rig.pool r U (hval j)
       (ieval R i_1)))) (reval (HDist.measure (cool p ((q - (hval j + 1)) * m) i)) fun i => h i i_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 qqi3 _ qqi4 qqi5
        let qq4 : (Space.{1}) := internalSpace Dyn
        have qq6 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qqi2)
        let qq7 := cool p ((q - (hval j + 1)) * m) i
        let qq8 := HDist.measure qq7
        have qq20 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El A) (qq3 : Plot qq2) => have qq9 := (fun (qq5 : NSA.Obj.El qq1.obj) => @HMeasure.slim_of_testable _ qq8 qq6 :); have qq11 := (fun (qq10 : NSA.Obj.El qq1.obj) =>
          @instModMassMeasure (Stop k) G qq7 :); have qq12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) qq1 :); have qq13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (Stop k))) qq8 qq1 :);
          have qq14 := (@Rig.legal_pool _ kx C c I D X Z _ _ qqi1 qqi2 _ qqi3 r qq1 :); have qq15 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U qq1 :); have qq16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
          (hval j + 1) qq1 :); have qq17 := (Plot.app (@legal_ieval_const A (Setlist q I D m) R qq1) qq3 :); have qq18 := (Plot.app (Plot.app (Plot.app qq14 qq15) qq16) qq17 :); (@plot_reval _ _ _ _ qq9 _ qq11 qq12 qq13 (Plot.app
          (@legal_stock _ kx C X _ qqi2 qq1) qq18) :)
        let qq21 := Space.witness qq4
        have qq22 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) qq4 qq21 (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => rexpect qq7 (stock (Rig.pool r U (hval j + 1) (ieval R i)))) qq20
        have qq23 := @instHFiniteOfTestable _ qqi4
        let qq24 := HDist.measure (HDist.unif A)
        have qq25 := @HMeasure.slim_of_testable _ qq24 qqi4
        have qq26 := @instModMassMeasure A G (HDist.unif A)
        have qq27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq24) (fun i => rexpect qq7 (stock (Rig.pool r U (hval j + 1) (ieval R i)))) qq22
        let qq32 := HDist.measure (cool p ((q - hval j) * m) i)
        have qq35 := @instModMassMeasure (Stop k) G (cool p ((q - hval j) * m) i)
        have qq45 := fun (qq28 : Probe) (qq29 : NSA.Obj.El qq28.obj → NSA.Obj.El A) (qq30 : Plot qq29) => have qq33 := (fun (qq31 : NSA.Obj.El qq28.obj) => @HMeasure.slim_of_testable _ qq32 qq6 :); have qq36 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) qq28 :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (Stop k))) qq32 qq28 :); have qq38 := (@Rig.legal_pool _ kx C c I D X Z _ _ qqi1 qqi2 _ qqi3 r qq28 :);
          have qq39 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U qq28 :); have qq40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) qq28 :); have qq41 := (Plot.app (@legal_ieval_const A
          (Setlist q I D m) R qq28) qq30 :); have qq42 := (Plot.app (Plot.app (Plot.app qq38 qq39) qq40) qq41 :); have qq43 := (Plot.app (@legal_stock _ kx C X _ qqi2 qq28) qq42 :);
          (@plot_reval _ _ _ _ qq33 _ (fun (qq34 : NSA.Obj.El qq28.obj) => qq35) qq36 qq37 qq43 :)
        have qq46 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) qq4 qq21 (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => rexpect (cool p ((q - hval j) * m) i) (stock (Rig.pool r U (hval j)
          (ieval R i_1)))) qq45
        have qq47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq24) (fun i_1 => rexpect (cool p ((q - hval j) * m) i) (stock (Rig.pool r U (hval j) (ieval R i_1)))) qq46
        have qq65 := fun (qq48 : Probe) (qq49 : NSA.Obj.El qq48.obj → NSA.Obj.El A) (qq50 : Plot qq49) => have qq52 := (fun (qq51 : NSA.Obj.El qq48.obj) => @HMeasure.slim_of_testable _ qq8 qq6 :); have qq54 := (fun
          (qq53 : NSA.Obj.El qq48.obj) => @instModMassMeasure (Stop k) G qq7 :); have qq55 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) qq48 :); have qq56 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure
          (Stop k))) qq8 qq48 :); have qq63 := (fun (qq57 : Probe) (qq58 : NSA.Obj.El (Arr qq57.obj qq48.obj)) (qq59 : NSA.Obj.El qq57.obj → NSA.Obj.El (Stop k)) (qq60 : Plot qq59) => have qq61 := (Plot.app
          (@legal_ieval_const qq57.obj qq48.obj qq58 qq57) (plot_id qq57) :); (Plot.app (Plot.app (lh qq57) qq60) (Plot.app (Plot.asLegal qq50 qq57) qq61) :) :); have qq64 := (@plot_fun qq48 (fun i => NSA.Obj.El (Stop k)) (fun i x =>
          Scale.R G) qq4 qq21 (fun i => instLawElInternalSpaceDyn (Stop k)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => h i_1 (qq49 i)) qq63 :); (@plot_reval _ _ _ _ qq52 _ qq54 qq55 qq56 qq64 :)
        have qq66 := @instModMassMeasure (Stop k) G qq7
        have qq67 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) qq4 qq21 (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => reval qq8 fun i_1 => h i_1 i) qq65
        have qq68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq24) (fun i => reval qq8 fun i_1 => h i_1 i) qq67
        have qq69 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have qq70 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq25 qq26 _ (@instSupportSupp A qq24)
        have qq71 := @Scale.instIsStrictOrderedRingR G
        have qq72 := @instDisplayRElRexpectOfNat _ G _ qq25
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ (Sums.sub _ qq27 qq47) qq68 qq69 qqq0)); intro a
    rw [e,cool_add (hf := by exact fun I_1 => Plot.app (legal_stock I_1) (legal_auto (Rig.pool r U (hval j) (ieval R a)) I_1)) _ _ _ _ _]
    (suffices qqq0 : ∀ (i : NSA.Obj.El (Stop k)), AlmostLE (Clock.d c) (stock (Rig.pool r U (hval j + 1) (ieval R a)) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval R a)))) (h i a) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 qqi3 _ _ _
        have qq6 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Stop k)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) (Rig.pool r U (hval j + 1) (ieval R a)) qq1 :);
          (Plot.app (Plot.app (@legal_stock _ kx C X _ qqi2 qq1) qq4) qq3 :)
        let qq7 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have qq8 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => stock (Rig.pool r U (hval j + 1)
          (ieval R a)) i) qq6
        let qq9 := cool p ((q - (hval j + 1)) * m) i
        let qq10 : ((NSA.Obj.El (Stop k) → Scale.R G) → Scale.R G) := rexpect qq9
        let qq11 := HDist.measure qq9
        have qq12 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qqi2)
        have qq13 := @HMeasure.slim_of_testable _ qq11 qq12
        have qq14 := @instModMassMeasure (Stop k) G qq9
        have qq15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) qq10 (instSummatorRElReval qq11) (fun i => stock (Rig.pool r U (hval j + 1) (ieval R a)) i) qq8
        have qq29 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
        have qq33 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ)))
        have qq40 := fun (qq16 : Probe) (qq17 : NSA.Obj.El qq16.obj → NSA.Obj.El (Stop k)) (qq18 : Plot qq17) => have qq21 := (fun (qq19 : NSA.Obj.El qq16.obj) => @HMeasure.slim_of_testable _ (HDist.measure (cool p m (qq17 qq19))) qq12 :);
          have qq24 := (fun (qq22 : NSA.Obj.El qq16.obj) => @instModMassMeasure (Stop k) G (cool p m (qq17 qq22)) :); have qq25 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) qq16 :); have qq28 := (fun
          (qq26 : NSA.Obj.El qq16.obj) => @HDist.measure._proof_1 (Stop k) (cool p m (qq17 qq26)) :); have qq30 := (@legal_auto _ _ _ qq29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
          (Stop k)) qq16 :); have qq32 := (fun (qq31 : NSA.Obj.El qq16.obj) => @cool._proof_1 k p m (qq17 qq31) :); have qq34 := (@legal_auto _ _ _ qq33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ)
          (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) m) qq16 :); have qq35 := (Transfer.Prog.plot_push _ (fun ρ => Fin
          (ρ.1.1.2 + 1)) qq34 qq18 :); have qq36 := (@Transfer.Prog.plot_push _ _ (fun ρ => FProb ρ.2) _ _ (fun i => cool p m (qq17 i)) qq30 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq32 qq35) :); have qq37 := (@legal_auto _ _ _
          (@Sub.instAllLegal G kx C (Stage X k)) (Rig.pool r U (hval j) (ieval R a)) qq16 :); have qq38 := (Plot.app (@legal_stock _ kx C X _ qqi2 qq16) qq37 :);
          (@plot_reval _ _ _ _ qq21 _ qq24 qq25 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq28 qq36) qq38 :)
        have qq41 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => rexpect (cool p m i) (stock (Rig.pool r U
          (hval j) (ieval R a)))) qq40
        have qq42 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) qq10 (instSummatorRElReval qq11) (fun i => rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval R a)))) qq41
        have qq47 := fun (qq43 : Probe) (qq44 : NSA.Obj.El qq43.obj → NSA.Obj.El (Stop k)) (qq45 : Plot qq44) => Plot.app (Plot.app (lh qq43) qq45) (@legal_auto _ _ _ (NSA.instAllLegalEl A) a qq43)
        have qq48 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => h i a) qq47
        have qq49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) qq10 (instSummatorRElReval qq11) (fun i => h i a) qq48
        have qq50 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have qq51 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq13 qq14 _ (@instSupportSupp (Stop k) qq11)
        have qq52 := @Scale.instIsStrictOrderedRingR G
        have qq53 := @instDisplayRElRexpectOfNat _ G _ qq13
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay qq10 false (Clock.d c)) _ _ _ _ (Sums.sub _ qq15 qq42) qq49 qq50 qqq0)); intro; exact AlmostLE.of_le le_rfl

  have gain : v q - v 0 ≤ₐ[c.d] G.res q * b := by
    rw [←lv.sum_step]
    conv_rhs => rw [←hcard_hFin q, ←Scale.sum_const]
    have km : G.res (hcard (HFin q)) ≼ₐ[c.d] 1 := by rwa [hcard_hFin]
    (suffices qqq0 : ∀ (i : NSA.Obj.El (HFin q)), AlmostLE (Clock.d c) (v (hval i + 1) - v (hval i)) b from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 _ _ _
        have qq10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have qq18 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (HFin q)) (qq3 : Plot qq2) => have qq6 := (fun (qq4 : NSA.Obj.El qq1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (qq2 qq4)) 1 :);
          have qq7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq1 :); have qq9 := (fun (qq8 : NSA.Obj.El qq1.obj) => @hval._proof_1 q (qq2 qq8) :); have qq11 := (@legal_auto _ _ _ qq10
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q) qq1 :); have qq12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) qq11 qq3 :); have qq13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval
          (qq2 i)) qq7 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq9 qq12) :); have qq14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 qq1 :); have qq15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq6 (Transfer.Prog.plot_push _ (fun ρ =>
          ℕ) qq13 qq14) :); have qq16 := (Plot.app (@Scale.legal_sub G qq1) (Plot.app (lv qq1) qq15) :); have qq17 := (@Plot.app _ _ _ _ _ _ _ _ (lv qq1) (fun i => hval (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq9 qq12) :);
          (Plot.app qq16 qq17 :)
        have qq19 := @legal_fun (NSA.Obj.El (HFin q)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin q)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => v
          (hval i + 1) - v (hval i)) qq18
        have qq20 := @Scale.small_hFinite _ _ qqi1
        have qq21 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin q))) (@Scale.Small.testable _ _ qqi1)
        have qq22 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq21
        have qq23 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi1)
        have qq24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin q)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin q)))) (fun i => v (hval i + 1) - v (hval i)) qq19
        have qq28 := fun (qq25 : Probe) (qq26 : NSA.Obj.El qq25.obj → NSA.Obj.El (HFin q)) (qq27 : Plot qq26) => @legal_auto _ _ _ (Scale.instAllLegalR G) b qq25
        have qq29 := @legal_fun (NSA.Obj.El (HFin q)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin q)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => b) qq28
        have qq30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin q)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin q)))) (fun i => b) qq29
        have qq31 := @instSupportCount (HFin q) (HFinset.univ (HFin q))
        have qq32 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq22 qq23 _ qq31
        have qq33 := @Scale.instIsStrictOrderedRingR G
        have qq34 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ qq20 qq23
        have qq35 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ qq20 (@Scale.Small.testable _ _ qqi1) qq23
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay Scale.sum false (Clock.d c)) _ _ _ _ qq24 qq30 km qqq0))
    exact cost

  apply AlmostLE.trans _ gain
  apply AlmostLE.of_le
  have last : v q = ravg fun a => stock (r.pool U q (R a)) i := by
    unfold v
    (suffices qqq0 : ∀ (i_1 : NSA.Obj.El A), rexpect (cool p ((q - q) * m) i) (stock (Rig.pool r U q (ieval R i_1))) = stock (Rig.pool r U q (ieval R i_1)) i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 qqi3 _ qqi4 qqi5
        have qq5 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qqi2)
        let qq6 := cool p ((q - q) * m) i
        have qq7 := @HMeasure.slim_of_testable _ (HDist.measure qq6) qq5
        have qq18 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El A) (qq3 : Plot qq2) => have qq9 := (fun (qq8 : NSA.Obj.El qq1.obj) => @instModMassMeasure (Stop k) G qq6 :); have qq10 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) (Stop k) qq1 :); have qq11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (Stop k))) (HDist.measure qq6) qq1 :); have qq12 := (@Rig.legal_pool _ kx C c I D X Z _ _ qqi1 qqi2 _ qqi3 r qq1 :);
          have qq13 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U qq1 :); have qq14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q qq1 :); have qq15 := (Plot.app (@legal_ieval_const A
          (Setlist q I D m) R qq1) qq3 :); have qq16 := (Plot.app (Plot.app (Plot.app qq12 qq13) qq14) qq15 :); (@plot_reval _ _ _ _ (fun (qq4 : NSA.Obj.El qq1.obj) => qq7) _ qq9 qq10 qq11 (Plot.app
          (@legal_stock _ kx C X _ qqi2 qq1) qq16) :)
        have qq19 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => rexpect qq6 (stock
          (Rig.pool r U q (ieval R i)))) qq18
        have qq20 := @instHFiniteOfTestable _ qqi4
        let qq21 := HDist.measure (HDist.unif A)
        have qq22 := @HMeasure.slim_of_testable _ qq21 qqi4
        have qq23 := @instModMassMeasure A G (HDist.unif A)
        have qq24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq21) (fun i => rexpect qq6 (stock (Rig.pool r U q (ieval R i)))) qq19
        have qq35 := fun (qq25 : Probe) (qq26 : NSA.Obj.El qq25.obj → NSA.Obj.El A) (qq27 : Plot qq26) => have qq28 := (@Rig.legal_pool _ kx C c I D X Z _ _ qqi1 qqi2 _ qqi3 r qq25 :); have qq29 := (@legal_auto _ _ _
          (@Sub.instAllLegal G kx C (Stage X k)) U qq25 :); have qq30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q qq25 :); have qq31 := (Plot.app (@legal_ieval_const A (Setlist q I D m) R qq25) qq27 :); have qq32 := (Plot.app
          (Plot.app (Plot.app qq28 qq29) qq30) qq31 :); have qq33 := (Plot.app (@legal_stock _ kx C X _ qqi2 qq25) qq32 :); have qq34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i qq25 :); (Plot.app qq33 qq34 :)
        have qq36 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => stock (Rig.pool r U q
          (ieval R i_1)) i) qq35
        have qq37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq21) (fun i_1 => stock (Rig.pool r U q (ieval R i_1)) i) qq36
        have qq38 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq22 qq23 _ (@instSupportSupp A qq21)
        have qq39 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ qq24 qq37 True.intro qqq0)); intro; rw [show (q-q)*m=0 by 
                                            (suffices qqq0 : ∀ {x37 : ℕ}, ∀ {x38 : ℕ}, @Eq ℕ ((x37 - x37) * x38) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2 qq6 qq3 :);
                                                  have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q q) _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q - q) _ (fun i =>
                                                  qq2 i - qq2 i) (@Transfer.Prog.models_empty qq1) qq8 :); have qq16 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : NSA.Rep qq1 m qq4) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ m _ qq4 qq9 qq5 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (q - q) m) _ qq10 :); have qq12 := (Transfer.tr_eq _ _ _ _ _ _ qq11
                                                  (@Transfer.tr_std qq1 ℕ 0) :); have qq14 := (fun (qq13 : ShelfModel.Sample) => @qqq0 (qq2 qq13) (qq4 qq13) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq12 qq14) :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
                                                exact Transfer.doneClose _ _ qq20); rename_i qqc6 _ qqc4 qqc3 _ _ _; clear m qqc6 q qqc4 qqc3 tally qm R T eq step v lv cost gain; intro q m); simp,cool_zero (hf := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I_1 => Plot.app (legal_stock I_1) (legal_auto (Rig.pool r U q (ieval R p4_7)) I_1)) _ _ _]
  have start : v 0 = rexpect (cool p (q*m) i) (stock U) := by
    unfold v; rw [show q-0=q by (suffices qqq0 : ∀ {x37 : ℕ}, @Eq ℕ (@HSub.hSub ℕ ℕ ℕ _ x37 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) x37 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have qq11 := fun (qq1 : ShelfModel.Stage) => have qq9 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2
                                      (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq4 (@Transfer.tr_std qq1 ℕ 0) :);
                                      have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q 0) _ qq5 :); have qq8 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq6 qq3) (fun (qq7 : ShelfModel.Sample) =>
                                      @qqq0 (qq2 qq7)) :); (Transfer.doneBase qq1 _ qq8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq9 :)
                                    exact Transfer.doneClose _ _ qq11); rename_i qqc3 qqc2 _ _; clear q qqc3 qqc2 tally qm R T eq step v lv cost gain last; intro q); simp]
    simp [Rig.pool_zero]
  have x : stock U i - v q ≤ ravg (fun a => ((r.run k (T a)).image U).dim) := by
    rw [last]; (suffices qqq0 : ∀ (i_1 : NSA.Obj.El A), stock U i - stock (Rig.pool r U q (ieval R i_1)) i ≤ Sub.dim (Hom.image (Rig.run r k (ieval T i_1)) U) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6
                   have qq1 := @instHFiniteOfTestable _ qqi5
                   let qq2 := HDist.measure (HDist.unif A)
                   have qq3 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ qq2 qqi5)
                   have qq4 := @Display.probability _ _ _ _ _ _ qq3 (stock U i) rfl
                   have qq14 := fun (qq5 : Probe) (qq6 : NSA.Obj.El qq5.obj → NSA.Obj.El A) (qq7 : Plot qq6) => have qq8 := (@Rig.legal_pool _ kx C c I D X Z _ _ qqi1 qqi2 _ qqi3 r qq5 :); have qq9 := (@legal_auto _ _ _
                     (@Sub.instAllLegal G kx C (Stage X k)) U qq5 :); have qq10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q qq5 :); have qq11 := (Plot.app (@legal_ieval_const A (Setlist q I D m) R qq5) qq7 :);
                     have qq12 := (Plot.app (@legal_stock _ kx C X _ qqi2 qq5) (Plot.app (Plot.app (Plot.app qq8 qq9) qq10) qq11) :); have qq13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i qq5 :); (Plot.app qq12 qq13 :)
                   have qq15 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => stock
                     (Rig.pool r U q (ieval R i_1)) i) qq14
                   have qq16 := @HMeasure.slim_of_testable _ qq2 qqi5
                   have qq17 := @instModMassMeasure A G (HDist.unif A)
                   have qq18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq2) (fun i_1 => stock (Rig.pool r U q (ieval R i_1)) i) qq15
                   have qq30 := fun (qq19 : Probe) (qq20 : NSA.Obj.El qq19.obj → NSA.Obj.El A) (qq21 : Plot qq20) => have qq22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z (q * m)) qq19 :); have qq23 := (@legal_auto _ _ _
                     (@Obj.instAllLegal G kx C) (Stage X k) qq19 :); have qq24 := (Plot.app (Plot.app (@Hom.legal_image G kx C qq19) qq23) qq22 :); have qq25 := (@Rig.legal_run _ kx C c X Z I D r _ qqi4 _ qqi2 qq19 :);
                     have qq26 := (Plot.app (@legal_ieval_const A (Choir I D (q * m)) T qq19) qq21 :); have qq27 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U qq19 :); have qq28 := (Plot.app (Plot.app qq24
                     (Plot.app qq25 qq26)) qq27 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C qq19) qq22) qq28 :)
                   have qq31 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.dim
                     (Hom.image (Rig.run r k (ieval T i)) U)) qq30
                   have qq32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) ravg (instSummatorRElReval qq2) (fun i => Sub.dim (Hom.image (Rig.run r k (ieval T i)) U)) qq31
                   have qq33 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq16 qq17 _ (@instSupportSupp A qq2)
                   have qq34 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ qq4 qq18) qq32 True.intro qqq0)); intro
    rw [eq]; exact r.pool_income ..
  have y : rexpect (cool p (q*m) i) (fun j => (band X j i ⊓ U).dim) ≤ stock U i - v 0 := by
    rw [start]; (suffices qqq0 : ∀ i_1 ∈ HMeasure.supp (HDist.measure (cool p (q * m) i)), Sub.dim (band X i_1 i ⊓ U) ≤ stock U i - stock U i_1 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qqi1 _ _ _ _
                    have qq10 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Stop k)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) qq1 :); have qq5 := (@legal_auto _ _ _
                      (NSA.instAllLegalEl (Stop k)) i qq1 :); have qq6 := (Plot.app (Plot.app (@legal_band _ kx C X _ qqi1 qq1) qq3) qq5 :); have qq7 := (Plot.app (Plot.app (@Sub.legal_inf G kx C qq1) qq4) qq6 :);
                      have qq8 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U qq1 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C qq1) qq4) (Plot.app qq7 qq8) :)
                    have qq11 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                      (fun i_1 => Sub.dim (band X i_1 i ⊓ U)) qq10
                    let qq12 : ((NSA.Obj.El (Stop k) → Scale.R G) → Scale.R G) := rexpect (cool p (q * m) i)
                    let qq13 := HDist.measure (cool p (q * m) i)
                    have qq14 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qqi1)
                    have qq15 := @HMeasure.slim_of_testable _ qq13 qq14
                    have qq16 := @instModMassMeasure (Stop k) G (cool p (q * m) i)
                    have qq17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) qq12 (instSummatorRElReval qq13) (fun i_1 => Sub.dim (band X i_1 i ⊓ U)) qq11
                    have qq18 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq15) (stock U i) rfl
                    have qq24 := fun (qq19 : Probe) (qq20 : NSA.Obj.El qq19.obj → NSA.Obj.El (Stop k)) (qq21 : Plot qq20) => have qq22 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U qq19 :); have qq23 := (Plot.app
                      (@legal_stock _ kx C X _ qqi1 qq19) qq22 :); (Plot.app qq23 qq21 :)
                    have qq25 := @legal_fun (NSA.Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                      stock U i) qq24
                    have qq26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Stop k)) qq12 (instSummatorRElReval qq13) (fun i => stock U i) qq25
                    have qq27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq15 qq16 _ (@instSupportSupp (Stop k) qq13)
                    have qq28 := @Scale.instIsStrictOrderedRingR G
                    exact @Sums.along _ _ _ _ _ LE.le false (Attains.instAscendLe qq12 false) _ _ _ _ qq17 (Sums.sub _ qq18 qq26) True.intro qqq0)); intro j h
    exact band_bound U (cool_support l u _ _ _ h)
  linarith only [x,y]

end OAI.NumberTheory.EllipticRank.SAM
