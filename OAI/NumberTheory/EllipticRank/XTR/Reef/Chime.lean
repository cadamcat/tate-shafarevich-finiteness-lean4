-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Span
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Pier

namespace Silent
variable {p : Pier A} (h : Silent p f X m)
include h

/-- Mark for reading a form (in particular any XOR) via first singleton. -/
def note (w : Form) (t : ℝˢ) : Pool V (Sea A) m :=
  mark m (fun u => X {fst p} (castForm p w u)) t (by have l : Legal X := h.lx; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto {fst p} J)) (Plot.app (legal_ieval_const (castForm p w) J) ‹Plot x›))

variable {w : Form} {q : HPerm (Sea A)} {i : A}

set_option maxHeartbeats 4000000 in
theorem tone (k : At p w q i) (t) :
    h.traceCut {i} q t ≤ h.note w (t-strip) ∧ h.note w t ≤ h.traceCut {i} q (t-strip) := by
  obtain ⟨g,e⟩ : ∃ g : HPerm A, g i = fst p := by
    (suffices qqq0 : ∀ {A : Type} {i : A} {p : Ports A}, ∃ (g : A ≃ A), DFunLike.coe g i = p.a from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq36 := fun (qq1 : ShelfModel.Stage) => have qq34 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 A qq2) => have qq33 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → qq2 (qq4.run i))
          (qq6 : Rep qq4.stage i qq5) => have qq31 := (fun (qq7 : Reidx qq4.stage) (qq8 : (i : ShelfModel.Sample) → Ports (qq2 (qq4.run (qq7.run i)))) (qq9 : Rep qq7.stage p qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run (qq7.run i))) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run (qq7.run i))) qq10 (Rep.reidx (Rep.reidx qq3 qq4) qq7) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq11 :); have qq25 := (fun (qq13 : NSA.Obj.El
          (HPerm A)) (qq14 : Reidx qq7.stage) (qq15 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq7.run (qq14.run i))) ≃ qq2 (qq4.run (qq7.run (qq14.run i)))) (qq16 : Rep qq14.stage qq13 qq15) => have qq17 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq3 qq4) qq7) qq14 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run (qq7.run (qq14.run i)))) (@Transfer.Prog.models_empty qq14.stage) qq17 :);
          have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run (qq7.run (qq14.run i)))) qq18 qq17 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
          (HEquiv A A) _ qq13 _ qq15 qq19 qq16 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => qq5 (qq7.run (qq14.run i))) qq20 (Rep.reidx (Rep.reidx qq6 qq7) qq14) :);
          have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 A A qq13 i) _ qq21 :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq18
          (@Rep.reidx _ _ _ p qq8 qq9 qq14)) :); (Transfer.tr_eq _ _ (HEquiv.eval qq13 i) (fst p) _ _ qq22 qq23 :) :); have qq26 := (@Transfer.tr_ex qq7.stage (HPerm A) (fun i => qq2 (qq4.run (qq7.run i)) ≃ qq2 (qq4.run (qq7.run i)))
          (fun g => HEquiv.eval g i = fst p) (fun i g => DFunLike.coe g (qq5 (qq7.run i)) = (qq8 i).a) qq12 qq25 :); have qq29 := (fun (qq27 : ShelfModel.Sample) => @qqq0 (qq2 (qq4.run (qq7.run qq27))) (qq5 (qq7.run qq27)) (qq8 qq27) :);
          (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq26 qq29) :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ A qq2 qq3 qq4))) qq31 :) :); (Transfer.discharge _ _ _ _ _ qq3 qq33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq34 :)
        exact Transfer.doneClose _ _ qq36); rename_i qqc0; clear A qqc0 X f p h q i tone k; intro A i p); classical
    exact ⟨Equiv.swap i p.a,by simp⟩
  have l : Legal X := h.lx
  have d : Small pebble m (d2 (fun x => X {i} (q x)) (fun x => X {fst p} (castForm p w x))) := by
    have d := h.surf.perm {i} g
    rw [show himage g {i} = {fst p} from by (suffices qqq0 : ∀ {A : Type} (g : A ≃ A) {i : A} {p : Ports A}, DFunLike.coe g i = p.a → Finset.map (Equiv.toEmbedding g) {i} = {p.a} from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have qq48 := fun (qq1 : ShelfModel.Stage) => have qq46 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 A qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ A _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ qq2 qq4 qq3 :);
                                                  have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq5 :); have qq45 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) ≃ qq2 (qq7.run i))
                                                  (qq9 : Rep qq7.stage g qq8) => have qq43 := (fun (qq10 : Reidx qq7.stage) (qq11 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq10.run i))) (qq12 : Rep qq10.stage i qq11) => have qq41 := (fun
                                                  (qq13 : Reidx qq10.stage) (qq14 : (i : ShelfModel.Sample) → Ports (qq2 (qq7.run (qq10.run (qq13.run i))))) (qq15 : Rep qq13.stage p qq14) => have qq16 := (Rep.reidx (Rep.reidx
                                                  (Rep.reidx qq3 qq7) qq10) qq13 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq7.run (qq10.run (qq13.run i))))
                                                  (@Transfer.Prog.models_empty qq13.stage) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq7.run (qq10.run
                                                  (qq13.run i)))) qq17 qq16 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A A) _ g _ (fun i => qq8 (qq10.run (qq13.run i))) qq18 (@Rep.reidx _ _ _ g _
                                                  (@Rep.reidx _ _ _ g qq8 qq9 qq10) qq13) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => qq11 (qq13.run i)) qq19 (Rep.reidx qq12 qq13) :);
                                                  have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 A A g i) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Ports ρ.2) (Pier A) _ p _ qq14 qq17 qq15 :);
                                                  have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ qq22 :); have qq24 := (Transfer.tr_eq _ _ (HEquiv.eval g i) (fst p) _ _ qq21 qq23 :); have qq40 := (fun
                                                  (qq25 : Reidx qq13.stage) (qq26 : ∀ (i : ShelfModel.Sample), DFunLike.coe (qq8 (qq10.run (qq13.run (qq25.run i)))) (qq11 (qq13.run (qq25.run i))) = (qq14 (qq25.run i)).a) =>
                                                  have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq7.run (qq10.run (qq13.run (qq25.run i))))) (@Transfer.Prog.models_empty qq25.stage)
                                                  (Rep.reidx qq16 qq25) :); have qq28 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g qq8 qq9 qq10) qq13) qq25 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2)
                                                  (HPerm A) _ g _ (fun i => qq8 (qq10.run (qq13.run (qq25.run i)))) qq27 qq28 :); have qq30 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A i) _
                                                  (@Transfer.Prog.models_push _ _ _ A _ i _ _ qq27 (@Rep.reidx _ A _ i _ (Rep.reidx qq12 qq13) qq25)) :); have qq31 := (@Transfer.Prog.models_push qq25.stage
                                                  ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Finset ρ.1.2) (HFinset A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm A)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) g) ({i}) (fun i => ⟨⟨PUnit.unit, qq2 (qq7.run (qq10.run (qq13.run (qq25.run i))))⟩, qq8
                                                  (qq10.run (qq13.run (qq25.run i)))⟩) (fun i => {qq11 (qq13.run (qq25.run i))}) qq29 qq30 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 A g ({i})) _ qq31 :);
                                                  have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq27 (@Rep.reidx _ _ _ p qq14 qq15 qq25)) :);
                                                  have qq34 := (@Transfer.Prog.models_push qq25.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A)
                                                  (fst p) (fun i => ⟨PUnit.unit, qq2 (qq7.run (qq10.run (qq13.run (qq25.run i))))⟩) (fun i => (qq14 (qq25.run i)).a) qq27 qq33 :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@HFinset.instSingletonEl._proof_1 A (fst p)) _ qq34 :); have qq36 := (Transfer.tr_eq _ _ (himage g {i}) _ _ _ qq32 qq35 :); have qq38 := (fun (qq37 : ShelfModel.Sample) => qqq0 _
                                                  (qq26 qq37) :); (Transfer.doneBase qq25.stage _ (Transfer.finish _ _ qq36 qq38) :) :); (Transfer.dischargeProof _ _ _ e _ qq24 qq40 :) :); (Transfer.discharge _ _ (Pier A) _ _
                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx qq3 qq7) qq10))) qq41 :) :);
                                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx qq3 qq7) qq43 :) :); (Transfer.discharge _ _ (HPerm A) _ _ qq6 qq45 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq46 :)
                                                exact Transfer.doneClose _ _ qq48); rename_i qqc0; clear A qqc0 X f p h q i tone k g e l d; intro A g i p e); simpa, ← compose (lx := by exact fun I => Plot.app (l I) (legal_auto {i} I)) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto {fst p} J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape A Reed) (Tape A Reed)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape A Reed)) (Tape A Reed)) (align (sew g))) J) ‹Plot x›))) _ _ q] at d
    have v : (fun x => X {fst p} (align (sew g) (q x))) =
        (fun x => X {fst p} (castForm p w x)) := by
      funext x; apply h.surf.reads
      intro r
      unfold At at k; (suffices qqq0 : ∀ (capture capture_1 capture_2 : ℕ) {A : Type} {q : ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) ≃ ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)} {i : A} {p : Ports A}, (∀ (u : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)
                         (r : (Fin capture × Fin capture_1) × Fin capture_2), Eq (α := Bool) (DFunLike.coe (β := fun (x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) =>
                         (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) q u r i : Bool) ((fun (u : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) (r : (Fin capture × Fin capture_1) × Fin capture_2) (x : A) => w
                         (Ports.key p (u r))) u r p.a : Bool)) → ∀ (g : A ≃ A), DFunLike.coe (β := fun (x : A) => A) g i = p.a → ∀ (x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)
                         (r : (Fin capture × Fin capture_1) × Fin capture_2) (i : A), Membership.mem (γ := Finset A) {p.a} i → Eq (α := Bool) (DFunLike.coe
                         (F := ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) ≃ ((Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)) (α := (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) (β := fun
                         (x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) => (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) (Equiv.arrowCongr (Equiv.refl ((Fin capture × Fin capture_1) × Fin capture_2))
                         (Equiv.arrowCongr g (Equiv.refl Bool))) (DFunLike.coe (β := fun (x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) =>
                         (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) q x : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool) r i : Bool) ((fun (u : (Fin capture × Fin capture_1) × Fin capture_2 → A → Bool)
                         (r : (Fin capture × Fin capture_1) × Fin capture_2) (x : A) => w (Ports.key p (u r))) x r i : Bool) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let qq10 := GermKit.U.standard Type
                          let qq24 := Packet A
                          let qq103 := Arr Reed qq24
                          let qq108 := castForm p w
                          let qq200 := Tape A Reed
                          let qq201 := HEquiv.eval (align (sew g)) (HEquiv.eval q x)
                          let qq202 := ieval qq201 r
                          have qq217 := @HEquiv.eval._proof_1 qq200 qq200 (align (sew g)) (HEquiv.eval q x)
                          let qq243 := ieval (ieval qq108 x) r
                          have qq286 := fun (qq1 : ShelfModel.Stage) => have qq284 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 chunks qq2) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ qq2
                            (@Transfer.Prog.models_empty qq1) qq3 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _ (fun i => Fin
                            (qq2 i)) (@Transfer.Prog.models_empty qq1) qq12 :); have qq282 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 height qq4) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ qq4
                            (@Transfer.Prog.models_empty qq1) qq5 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Depth _ (fun i => Fin
                            (qq4 i)) qq13 qq15 :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2 i) × Fin (qq4 i))
                            (@Transfer.Prog.models_empty qq1) qq17 :); have qq280 := (fun (qq6 : ShelfModel.Sample → ℕ) (qq7 : Rep qq1 extent qq6) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ qq6
                            (@Transfer.Prog.models_empty qq1) qq7 :); have qq20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i => Fin
                            (qq6 i)) qq18 qq20 :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Reed _ (fun i => (Fin (qq2 i) × Fin
                            (qq4 i)) × Fin (qq6 i)) (@Transfer.Prog.models_empty qq1) qq22 :); have qq278 := (fun (qq8 : ShelfModel.Sample → Type) (qq9 : Rep qq1 A qq8) => have qq25 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) qq10 _ A _ qq8 (@Transfer.Prog.models_empty qq1) qq9 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Bit _ (fun i => Bool) qq25 (@Transfer.tr_std qq1 Type Bool) :);
                            have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ qq24 _ (fun i => qq8 i → Bool) qq23 qq27 :);
                            have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ (Sea A) _ (fun i => (Fin (qq2 i) × Fin (qq4 i)) × Fin
                            (qq6 i) → qq8 i → Bool) (@Transfer.Prog.models_empty qq1) qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ (Sea A) _ (fun i => (Fin (qq2 i) × Fin (qq4 i)) × Fin
                            (qq6 i) → qq8 i → Bool) qq30 qq29 :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq31 :); have qq276 := (fun (qq33 : Reidx qq1) (qq34 : (i : ShelfModel.Sample) → ((Fin (qq2
                            (qq33.run i)) × Fin (qq4 (qq33.run i))) × Fin (qq6 (qq33.run i)) → qq8 (qq33.run i) → Bool) ≃ ((Fin (qq2 (qq33.run i)) × Fin (qq4 (qq33.run i))) × Fin (qq6 (qq33.run i)) → qq8 (qq33.run i) → Bool))
                            (qq35 : Rep qq33.stage q qq34) => have qq274 := (fun (qq36 : Reidx qq33.stage) (qq37 : (i : ShelfModel.Sample) → qq8 (qq33.run (qq36.run i))) (qq38 : Rep qq36.stage i qq37) => have qq272 := (fun
                            (qq39 : Reidx qq36.stage) (qq40 : (i : ShelfModel.Sample) → Ports (qq8 (qq33.run (qq36.run (qq39.run i))))) (qq41 : Rep qq39.stage p qq40) => have qq42 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq33) qq36) qq39 :);
                            have qq43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => qq2 (qq33.run (qq36.run (qq39.run i)))) (@Transfer.Prog.models_empty qq39.stage) qq42 :);
                            have qq44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run i)))))
                            (@Transfer.Prog.models_empty qq39.stage) qq44 :); have qq46 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq33) qq36) qq39 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => qq4
                            (qq33.run (qq36.run (qq39.run i)))) (@Transfer.Prog.models_empty qq39.stage) qq46 :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq47 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) qq10 _ Depth _ (fun i => Fin (qq4 (qq33.run (qq36.run (qq39.run i))))) qq45 qq48 :); have qq50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq49 :); have qq51 := (Transfer.Prog.models_push _
                            (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run i)))) × Fin (qq4 (qq33.run (qq36.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) qq50 :); have qq52 := (Rep.reidx
                            (Rep.reidx (Rep.reidx qq7 qq33) qq36) qq39 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => qq6 (qq33.run (qq36.run (qq39.run i))))
                            (@Transfer.Prog.models_empty qq39.stage) qq52 :); have qq54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i => Fin
                            (qq6 (qq33.run (qq36.run (qq39.run i))))) qq51 qq54 :); have qq56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq55 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Reed _
                            (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run i)))) × Fin (qq4 (qq33.run (qq36.run (qq39.run i))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) qq56 :);
                            have qq58 := (Rep.reidx (Rep.reidx (Rep.reidx qq9 qq33) qq36) qq39 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run i))))
                            (@Transfer.Prog.models_empty qq39.stage) qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Bit _ (fun i => Bool) qq59 (@Transfer.tr_std qq39.stage Type Bool) :);
                            have qq61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq60 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ qq24 _ (fun i => qq8 (qq33.run (qq36.run
                            (qq39.run i))) → Bool) qq57 qq61 :); have qq63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq62 :); have qq128 := (fun (qq64 : NSA.Obj.El (Sea A)) (qq65 : Reidx qq39.stage)
                            (qq66 : (i : ShelfModel.Sample) → (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run i))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run i)))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run
                            (qq65.run i))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run i)))) → Bool) (qq67 : Rep qq65.stage qq64 qq66) => have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _ (fun i => Fin
                            (qq2 (qq33.run (qq36.run (qq39.run (qq65.run i)))))) (@Transfer.Prog.models_empty qq65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                            (@Transfer.Prog.models_empty qq65.stage) (@Rep.reidx _ _ _ _ _ qq42 qq65))) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Depth _ (fun i => Fin (qq4 (qq33.run (qq36.run (qq39.run
                            (qq65.run i)))))) qq68 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq65.stage) (@Rep.reidx _ _ _ _ _ qq46 qq65))) :);
                            have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run
                            (qq65.run i))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run i)))))) (@Transfer.Prog.models_empty qq65.stage) qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i => Fin
                            (qq6 (qq33.run (qq36.run (qq39.run (qq65.run i)))))) qq71 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq65.stage)
                            (@Rep.reidx _ _ _ _ _ qq52 qq65))) :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq72 :);
                            have qq126 : (∀ (qq74 : NSA.Obj.El Reed) (qq75 : Reidx qq65.stage) (qq76 : (i : ShelfModel.Sample) → (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run
                              (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))), Rep qq75.stage (α := fun (i : ShelfModel.Sample) => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) qq74 qq76 → Transfer.Tr qq75.stage (ieval (ieval
                              (HEquiv.eval q qq64) qq74) i = ieval (ieval (ieval qq108 qq64) qq74) (fst p)) fun (i : ShelfModel.Sample) => Eq (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                              (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                              (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))))) Bool) (DFunLike.coe (F := ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run
                              (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) ≃ ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run
                              (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool)) (β := fun (x : (Fin
                              (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8
                              (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) (qq34 (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))) (qq66 (qq75.run i)) (qq76 i))) (qq37 (qq39.run (qq65.run (qq75.run i))))).1.1.2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                              (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                              (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))))) Bool) (DFunLike.coe (F := ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run
                              (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) ≃ ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run
                              (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool)) (β := fun (x : (Fin
                              (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8
                              (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) (qq34 (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))) (qq66 (qq75.run i)) (qq76 i))) (qq37 (qq39.run (qq65.run (qq75.run i)))) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                              (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                              (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun
                              (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst
                              (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst
                              (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                              (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8
                              (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) Bool) (DFunLike.coe (F := ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) ≃ ((Fin (qq2 (qq33.run (qq36.run (qq39.run
                              (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run
                              (qq65.run (qq75.run i))))) → Bool)) (β := fun (x : (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run
                              (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run
                              (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) (qq34 (qq36.run
                              (qq39.run (qq65.run (qq75.run i))))) (qq66 (qq75.run i)) (qq76 i))) (qq37 (qq39.run (qq65.run (qq75.run i))))).2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                              (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                              (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8 (qq33.run (qq36.run (qq39.run (qq65.run
                              (qq75.run i))))))) Bool) fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk
                              (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) Bool))) => w (Ports.key (qq40 (qq65.run (qq75.run i))) (qq66 (qq75.run i) (qq76 i)))) (Ports.a (qq40
                              (qq65.run (qq75.run i)))) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
                              (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun
                              (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst
                              (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst
                              (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                              (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8
                              (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) Bool) fun (x : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
                              (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) Bool))) => w (Ports.key (qq40 (qq65.run
                              (qq75.run i))) (qq66 (qq75.run i) (qq76 i)))) (Ports.a (qq40 (qq65.run (qq75.run i))))).2)) := (fun (qq74 : NSA.Obj.El Reed) (qq75 : Reidx qq65.stage) (qq76 : (i : ShelfModel.Sample) → (Fin (qq2 (qq33.run
                            (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))))
                            (qq77 : Rep qq75.stage qq74 qq76) => have qq78 := (@ieval._proof_1 A Bit (ieval (HEquiv.eval q qq64) qq74) i :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run
                            (qq36.run (qq39.run (qq65.run (qq75.run i)))))) (@Transfer.Prog.models_empty qq75.stage) (@Rep.reidx _ qq10 _ A _ (@Rep.reidx _ qq10 _ A _ qq58 qq65) qq75) :); have qq80 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) qq10 _ Bit _ (fun i => Bool) qq79 (@Transfer.tr_std qq75.stage Type Bool) :); have qq81 := (@ieval._proof_1 Reed qq24 (HEquiv.eval q qq64) qq74 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                            (fixed ℕ) _ chunks _ (fun i => qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) (@Transfer.Prog.models_empty qq75.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq42 qq65) qq75) :);
                            have qq83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq82 :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run
                            (qq65.run (qq75.run i))))))) (@Transfer.Prog.models_empty qq75.stage) qq83 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => qq4 (qq33.run (qq36.run (qq39.run (qq65.run
                            (qq75.run i)))))) (@Transfer.Prog.models_empty qq75.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq46 qq65) qq75) :); have qq86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq85 :);
                            have qq87 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Depth _ (fun i => Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) qq84 qq86 :); have qq88 := (Transfer.Prog.rep_readType _
                            (fun ρ => ρ.1.2 × ρ.2) _ _ qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run
                            (qq36.run (qq39.run (qq65.run (qq75.run i))))))) (@Transfer.Prog.models_empty qq75.stage) qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => qq6 (qq33.run (qq36.run
                            (qq39.run (qq65.run (qq75.run i)))))) (@Transfer.Prog.models_empty qq75.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq52 qq65) qq75) :); have qq91 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Fin ρ.2) _ _ qq90 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i => Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) qq89 qq91 :);
                            have qq93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq92 :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Reed _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run
                            (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) (@Transfer.Prog.models_empty qq75.stage) qq93 :);
                            have qq95 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ qq24 _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) qq94 (@Transfer.Prog.rep_readType _ _ _ _ _ qq80) :);
                            have qq96 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq34 qq35 qq36) qq39) qq65) qq75 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ (Sea A) _ (fun i =>
                            (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8
                            (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) (@Transfer.Prog.models_empty qq75.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq95) :); have qq98 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            ρ.1.2 → ρ.2) _ _ qq95 :); have qq99 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ (Sea A) _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run
                            (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool) qq97 qq98 :);
                            have qq100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) _ q _ (fun i => qq34 (qq36.run (qq39.run (qq65.run (qq75.run i))))) qq99 qq96 :);
                            have qq101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Sea A) _ qq64 _ (fun i => qq66 (qq75.run i)) qq100 (@Rep.reidx _ _ _ qq64 qq66 qq67 qq75) :); have qq102 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@HEquiv.eval._proof_1 (Sea A) (Sea A) q qq64) _ qq101 :); have qq104 := (@Transfer.Prog.models_push qq75.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq103 (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty Reed) qq24) (HEquiv.eval q qq64) (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run
                            (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))⟩, qq8 (qq33.run (qq36.run (qq39.run
                            (qq65.run (qq75.run i))))) → Bool⟩) (fun i => DFunLike.coe (qq34 (qq36.run (qq39.run (qq65.run (qq75.run i))))) (qq66 (qq75.run i))) qq95 qq102 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) Reed _ qq74 _ qq76 qq104 qq77 :); have qq106 := (@Transfer.Prog.models_push qq75.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty A) Bit) (ieval (HEquiv.eval q qq64) qq74) (fun i => ⟨⟨PUnit.unit, qq8 (qq33.run (qq36.run
                            (qq39.run (qq65.run (qq75.run i)))))⟩, Bool⟩) (fun i => DFunLike.coe (qq34 (qq36.run (qq39.run (qq65.run (qq75.run i))))) (qq66 (qq75.run i)) (qq76 i)) qq80 (Transfer.Prog.rep_read _ _ _ _ _ qq81 _ qq105) :);
                            have qq107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => qq37 (qq39.run (qq65.run (qq75.run i)))) qq106 (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i _
                            (@Rep.reidx _ A _ i qq37 qq38 qq39) qq65) qq75) :); let qq109 := (ieval (ieval qq108 qq64) qq74 :); have qq110 := (@ieval._proof_1 Reed qq24 (ieval qq108 qq64) qq74 :); have qq111 := (Transfer.Prog.models_push _
                            (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) qq82 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq46 qq65) qq75) :);
                            have qq112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) qq111 (Rep.reidx (Rep.reidx qq52 qq65) qq75) :);
                            have qq113 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) qq112 (@Rep.reidx _ qq10 _ A _
                            (@Rep.reidx _ qq10 _ A _ qq58 qq65) qq75) :); have qq114 := (Transfer.Prog.models_push _ (fun ρ => Ports ρ.2) (Pier A) _ p _ (fun i => qq40 (qq65.run (qq75.run i))) qq113 (@Rep.reidx _ _ _ p _
                            (@Rep.reidx _ _ _ p qq40 qq41 qq65) qq75) :); have qq115 := (Transfer.Prog.rep_read _ _ _ _ _ (@castForm._proof_1 A p w) _ qq114 :); have qq116 := (@Transfer.Prog.models_push qq75.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Sea A) (Sea A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) qq10 Transfer.Prog.empty (Sea A)) (Sea A)) qq108 (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run
                            (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool⟩, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run
                            (qq75.run i)))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) → qq8 (qq33.run (qq36.run (qq39.run (qq65.run
                            (qq75.run i))))) → Bool⟩) (fun i u r x => w (Ports.key (qq40 (qq65.run (qq75.run i))) (u r))) qq99 qq115 :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Sea A) _ qq64 _ (fun i => qq66
                            (qq75.run i)) qq116 (@Rep.reidx _ _ _ qq64 qq66 qq67 qq75) :); have qq118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Sea A) (Sea A) qq108 qq64) _ qq117 :);
                            have qq119 := (@Transfer.Prog.models_push qq75.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq103 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty Reed) qq24) (ieval qq108 qq64) (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))) × Fin (qq4
                            (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))))⟩, qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i))))) → Bool⟩)
                            (fun i r x => w (Ports.key (qq40 (qq65.run (qq75.run i))) (qq66 (qq75.run i) r))) qq95 qq118 :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ qq74 _ qq76 qq119 qq77 :);
                            have qq121 := (@Transfer.Prog.models_push qq75.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty A) Bit) qq109 (fun i => ⟨⟨PUnit.unit, qq8 (qq33.run (qq36.run (qq39.run (qq65.run (qq75.run i)))))⟩, Bool⟩) (fun i x => w (Ports.key (qq40
                            (qq65.run (qq75.run i))) (qq66 (qq75.run i) (qq76 i)))) qq80 (Transfer.Prog.rep_read _ _ _ _ _ qq110 _ qq120) :); have qq122 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _
                            (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq79 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p qq40 qq41 qq65) qq75)) :); have qq123 := (@Transfer.Prog.models_push qq75.stage
                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty A) Bit) qq109) (fst p) (fun i => ⟨⟨⟨PUnit.unit, qq8 (qq33.run (qq36.run (qq39.run (qq65.run
                            (qq75.run i)))))⟩, Bool⟩, fun x => w (Ports.key (qq40 (qq65.run (qq75.run i))) (qq66 (qq75.run i) (qq76 i)))⟩) (fun i => (qq40 (qq65.run (qq75.run i))).a) qq121 qq122 :);
                            have qq124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit qq109 (fst p)) _ qq123 :); (Transfer.tr_eq _ _ (ieval (ieval (HEquiv.eval q qq64) qq74) i) (ieval qq109 (fst p)) _ _
                            (Transfer.Prog.rep_read _ _ _ _ _ qq78 _ qq107) qq124 :) :); (@Transfer.tr_all qq65.stage Reed (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq65.run i))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run
                            (qq65.run i)))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq65.run i)))))) (fun r => ieval (ieval (HEquiv.eval q qq64) r) i = ieval (ieval (ieval qq108 qq64) r) (fst p)) (fun i r => DFunLike.coe (qq34 (qq36.run
                            (qq39.run (qq65.run i)))) (qq66 i) r (qq37 (qq39.run (qq65.run i))) = w (Ports.key (qq40 (qq65.run i)) (qq66 i r))) qq73 qq126 :) :); have qq129 := (Transfer.tr_all (Sea A) _ (fun u =>
                            ∀ (r : NSA.Obj.El Reed), ieval (ieval (HEquiv.eval q u) r) i = ieval (ieval (ieval qq108 u) r) (fst p)) (fun i u => ∀ (r : (Fin (qq2 (qq33.run (qq36.run (qq39.run i)))) × Fin (qq4 (qq33.run (qq36.run
                            (qq39.run i))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run i))))), DFunLike.coe (qq34 (qq36.run (qq39.run i))) u r (qq37 (qq39.run i)) = w (Ports.key (qq40 i) (u r))) qq63 qq128 :); have qq271 := (fun
                            (qq130 : Reidx qq39.stage) (qq131 : ∀ (i : ShelfModel.Sample) (u : (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run i))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run i)))))) × Fin (qq6 (qq33.run
                            (qq36.run (qq39.run (qq130.run i))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run i)))) → Bool) (r : (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run i))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run
                            (qq130.run i)))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run i)))))), DFunLike.coe (qq34 (qq36.run (qq39.run (qq130.run i)))) u r (qq37 (qq39.run (qq130.run i))) = w (Ports.key (qq40 (qq130.run i))
                            (u r))) => have qq132 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run i))))) (@Transfer.Prog.models_empty qq130.stage) (Rep.reidx qq58 qq130) :);
                            have qq133 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run i))))) qq132 (Rep.reidx qq58 qq130) :); have qq134 := (Transfer.Prog.rep_readType _
                            (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq133 :); have qq270 := (fun (qq135 : Reidx qq130.stage) (qq136 : (i : ShelfModel.Sample) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run i))))) ≃ qq8 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run i)))))) (qq137 : Rep qq135.stage g qq136) => have qq138 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run i)))))) (@Transfer.Prog.models_empty qq135.stage) (@Rep.reidx _ qq10 _ A _ (Rep.reidx qq58 qq130) qq135) :); have qq139 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run i)))))) qq138 (Rep.reidx (Rep.reidx qq58 qq130) qq135) :); have qq140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
                            (HEquiv A A) _ g _ qq136 qq139 qq137 :); have qq141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ i _ (fun i => qq37 (qq39.run (qq130.run (qq135.run i)))) qq140 (@Rep.reidx _ A _ i _
                            (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i qq37 qq38 qq39) qq130) qq135) :); have qq142 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 A A g i) _ qq141 :);
                            have qq143 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq138 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p qq40 qq41 qq130) qq135)) :);
                            have qq144 := (Transfer.tr_eq _ _ (HEquiv.eval g i) (fst p) _ _ qq142 qq143 :); have qq228 := (Rep.reidx (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq34 qq35 qq36) qq39) qq130) qq135 :);
                            have qq269 := (fun (qq145 : Reidx qq135.stage) (qq146 : ∀ (i : ShelfModel.Sample), DFunLike.coe (qq136 (qq145.run i)) (qq37 (qq39.run (qq130.run (qq135.run (qq145.run i))))) = (qq40 (qq130.run (qq135.run
                            (qq145.run i)))).a) => have qq147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i)))))))
                            (@Transfer.Prog.models_empty qq145.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq42 qq130) qq135) qq145) :); have qq148 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Fin ρ.2) _ _ qq147 :); have qq149 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i))))))))
                            (@Transfer.Prog.models_empty qq145.stage) qq148 :); have qq150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run i))))))) (@Transfer.Prog.models_empty qq145.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq46 qq130) qq135) qq145) :); have qq151 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Fin ρ.2) _ _ qq150 :); have qq152 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Depth _ (fun i => Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i)))))))) qq149 qq151 :);
                            have qq153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq152 :); have qq154 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run i))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i)))))))) (@Transfer.Prog.models_empty qq145.stage) qq153 :); have qq155 := (Transfer.Prog.models_push _
                            (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i))))))) (@Transfer.Prog.models_empty qq145.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                            (@Rep.reidx _ _ _ _ _ qq52 qq130) qq135) qq145) :); have qq156 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq155 :); have qq157 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i =>
                            Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i)))))))) qq154 qq156 :); have qq158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq157 :);
                            have qq159 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Reed _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run i)))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i)))))))) (@Transfer.Prog.models_empty qq145.stage) qq158 :);
                            have qq160 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i))))))) (@Transfer.Prog.models_empty qq145.stage)
                            (@Rep.reidx _ qq10 _ A _ (Rep.reidx (Rep.reidx qq58 qq130) qq135) qq145) :); have qq161 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Bit _ (fun i => Bool) qq160
                            (@Transfer.tr_std qq145.stage Type Bool) :); have qq162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq161 :); have qq163 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ qq24 _ (fun i => qq8
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run i)))))) → Bool) qq159 qq162 :); have qq164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq163 :); have qq268 := (fun
                            (qq165 : Reidx qq145.stage) (qq166 : (i : ShelfModel.Sample) → (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i)))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run i))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i)))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run
                            (qq165.run i))))))) → Bool) (qq167 : Rep qq165.stage x qq166) => have qq168 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq42 qq130) qq135) qq145) qq165 :);
                            have qq169 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i))))))))
                            (@Transfer.Prog.models_empty qq165.stage) qq168 :); have qq170 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq169 :); have qq171 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _
                            (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i))))))))) (@Transfer.Prog.models_empty qq165.stage) qq170 :); have qq172 := (Rep.reidx (@Rep.reidx _ _ _ _ _
                            (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq46 qq130) qq135) qq145) qq165 :); have qq173 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => qq4 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run i)))))))) (@Transfer.Prog.models_empty qq165.stage) qq172 :); have qq174 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq173 :);
                            have qq175 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Depth _ (fun i => Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i))))))))) qq171 qq174 :);
                            have qq176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq175 :); have qq177 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run i)))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i))))))))) (@Transfer.Prog.models_empty qq165.stage) qq176 :);
                            have qq178 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq52 qq130) qq135) qq145) qq165 :); have qq179 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _
                            (fun i => qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run i)))))))) (@Transfer.Prog.models_empty qq165.stage) qq178 :); have qq180 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Fin ρ.2) _ _ qq179 :); have qq181 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i => Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run
                            (qq165.run i))))))))) qq177 qq180 :); have qq182 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq181 :); have qq192 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
                            (@Rep.reidx _ _ _ p qq40 qq41 qq130) qq135) qq145) qq165 :); have qq267 := (fun (qq183 : Reidx qq165.stage) (qq184 : (i : ShelfModel.Sample) → (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) (qq185 : Rep qq183.stage r qq184) => have qq229 := (Rep.reidx (Rep.reidx (Rep.reidx qq228 qq145) qq165) qq183 :); have qq260 := (fun (qq186 : NSA.Obj.El A)
                            (qq187 : Reidx qq183.stage) (qq188 : (i : ShelfModel.Sample) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))
                            (qq189 : Rep qq187.stage qq186 qq188) => have qq190 := (Rep.reidx (@Rep.reidx _ qq10 _ A _ (@Rep.reidx _ qq10 _ A _ (@Rep.reidx _ qq10 _ A _ (Rep.reidx (Rep.reidx qq58 qq130) qq135) qq145) qq165) qq183) qq187 :);
                            have qq191 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))
                            (@Transfer.Prog.models_empty qq187.stage) qq190 :); have qq193 := (Transfer.Prog.models_push _ (fun ρ => Ports ρ.2) (Pier A) _ p _ (fun i => qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))) qq191 (Rep.reidx (Rep.reidx qq192 qq183) qq187) :); have qq194 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ qq193 :); have qq195 := (@Transfer.Prog.models_push qq187.stage
                            ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty A) (fst p) (fun i => ⟨PUnit.unit, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))⟩) (fun i => (qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))).a) qq191 qq194 :);
                            have qq196 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (fst p)) _ qq195 :); have qq197 := (@Transfer.Prog.models_push qq187.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                            (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty A) ({fst p}) (fun i => ⟨PUnit.unit, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i)))))))))⟩) (fun i => {(qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))).a}) qq191 qq196 :); have qq198 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.2) A _ qq186 _ qq188 qq197 qq189 :); have qq199 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq198 :); have qq203 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => qq2
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) (@Transfer.Prog.models_empty qq187.stage) (@Rep.reidx _ _ _ _ _
                            (@Rep.reidx _ _ _ _ _ qq168 qq183) qq187) :); have qq204 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq203 :); have qq205 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Current.Piece _
                            (fun i => Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) (@Transfer.Prog.models_empty qq187.stage) qq204 :);
                            have qq206 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))
                            (@Transfer.Prog.models_empty qq187.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq172 qq183) qq187) :); have qq207 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq206 :);
                            have qq208 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Depth _ (fun i => Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))) qq205 qq207 :); have qq209 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq208 :); have qq210 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Row _ (fun i => Fin (qq2
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))) (@Transfer.Prog.models_empty qq187.stage) qq209 :); have qq211 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => qq6 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) (@Transfer.Prog.models_empty qq187.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ qq178 qq183) qq187) :);
                            have qq212 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq211 :); have qq213 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Sheet _ (fun i => Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) qq210 qq212 :); have qq214 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq213 :); have qq215 := (Transfer.Prog.models_push _
                            (fun ρ => Type) qq10 _ Reed _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))))
                            (@Transfer.Prog.models_empty qq187.stage) qq214 :); have qq216 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ qq24 _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run (qq187.run i))))))))) → Bool) qq215 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq10 _ _ _ _ qq191 (@Transfer.tr_std _ Type Bool))) :); have qq218 := (Rep.reidx
                            (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g qq136 qq137 qq145) qq165) qq183) qq187 :); have qq219 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm A) _ g _ (fun i => qq136
                            (qq145.run (qq165.run (qq183.run (qq187.run i))))) qq191 qq218 :); have qq220 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 A g) _ qq219 :); have qq221 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) qq10 _ A _ (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) qq215 qq190 :); have qq222 := (@Transfer.Prog.models_push qq187.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm qq24) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) qq10 Transfer.Prog.empty Reed) A) (sew g) (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run
                            (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))⟩, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))⟩) (fun i => Equiv.arrowCongr (qq136 (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))) (Equiv.refl Bool)) qq221 qq220 :); have qq223 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 A Reed (sew g)) _ qq222 :); have qq224 := (Transfer.Prog.models_push _ (fun ρ =>
                            Type) qq10 _ qq200 _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool) (@Transfer.Prog.models_empty qq187.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq216) :);
                            have qq225 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq216 :); have qq226 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ qq200 _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))) → Bool) qq224 qq225 :); have qq227 := (@Transfer.Prog.models_push qq187.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq200 qq200) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty qq200) qq200) (align (sew g)) (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))) → Bool⟩, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))))) (Equiv.arrowCongr (qq136 (qq145.run (qq165.run (qq183.run (qq187.run i))))) (Equiv.refl Bool))) qq226 qq223 :);
                            have qq230 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ (Sea A) _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin
                            (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool) (@Transfer.Prog.models_empty qq187.stage) qq225 :);
                            have qq231 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ (Sea A) _ (fun i => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin
                            (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool) qq230 qq225 :); have qq232 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) _ q _ (fun i => qq34 (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) qq231 (Rep.reidx qq229 qq187) :);
                            have qq233 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Sea A) _ x _ (fun i => qq166 (qq183.run (qq187.run i))) qq232 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x qq166 qq167 qq183) qq187) :);
                            have qq234 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 (Sea A) (Sea A) q x) _ qq233 :); have qq235 := (@Transfer.Prog.models_push qq187.stage
                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) qq200 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq200 qq200) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty qq200) qq200) (align (sew g))) (HEquiv.eval q x) (fun i => ⟨⟨⟨PUnit.unit, (Fin (qq2 (qq33.run
                            (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run
                            (qq165.run (qq183.run (qq187.run i))))))))) → Bool⟩, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool⟩, Equiv.arrowCongr (Equiv.refl ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))))) (Equiv.arrowCongr (qq136 (qq145.run (qq165.run (qq183.run (qq187.run i))))) (Equiv.refl Bool))⟩) (fun i => DFunLike.coe
                            (qq34 (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) (qq166 (qq183.run (qq187.run i)))) qq227 qq234 :); have qq236 := (@Transfer.Prog.models_push qq187.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq103 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) qq10 Transfer.Prog.empty Reed) qq24) qq201 (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run
                            (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))⟩, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl ((Fin (qq2
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))))) (Equiv.arrowCongr (qq136 (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))) (Equiv.refl Bool))) (DFunLike.coe (qq34 (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) (qq166 (qq183.run (qq187.run i))))) qq216
                            (Transfer.Prog.rep_read _ _ _ _ _ qq217 _ qq235) :); have qq237 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ r _ (fun i => qq184 (qq187.run i)) qq236 (@Rep.reidx _ _ _ r qq184 qq185 qq187) :);
                            have qq238 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed qq24 qq201 r) _ qq237 :); have qq239 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ Bit _ (fun i => Bool) qq191
                            (@Transfer.tr_std qq187.stage Type Bool) :); have qq240 := (@Transfer.Prog.models_push qq187.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty A) Bit) qq202 (fun i => ⟨⟨PUnit.unit, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))⟩, Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))))) (Equiv.arrowCongr (qq136 (qq145.run (qq165.run (qq183.run (qq187.run i))))) (Equiv.refl Bool))) (DFunLike.coe (qq34 (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) (qq166 (qq183.run (qq187.run i)))) (qq184 (qq187.run i))) qq239 qq238 :); have qq241 := (Transfer.Prog.models_push _ (fun ρ =>
                            ρ.1.1.2) A _ qq186 _ qq188 qq240 qq189 :); have qq242 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit qq202 qq186) _ qq241 :); have qq244 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                            (fixed ℕ) _ height _ (fun i => qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) qq203 (@Rep.reidx _ _ _ _ _
                            (@Rep.reidx _ _ _ _ _ qq172 qq183) qq187) :); have qq245 := (Rep.reidx (@Rep.reidx _ _ _ _ _ qq178 qq183) qq187 :); have qq246 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => qq6
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) qq244 qq245 :); have qq247 := (Transfer.Prog.models_push _ (fun ρ => Type) qq10 _ A _ (fun i => qq8
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) qq246 qq190 :); have qq248 := (Transfer.Prog.models_push _ (fun ρ => Ports ρ.2) (Pier A) _ p _ (fun i =>
                            qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))) qq247 (Rep.reidx (Rep.reidx qq192 qq183) qq187) :); have qq249 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@castForm._proof_1 A p w) _ qq248 :); have qq250 := (@Transfer.Prog.models_push qq187.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Sea A) (Sea A)) (Transfer.Prog.push
                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq10 Transfer.Prog.empty (Sea A)) (Sea A)) qq108 (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))) → Bool⟩, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) → qq8 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool⟩) (fun i u r x => w (Ports.key (qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))
                            (u r))) qq231 qq249 :); have qq251 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Sea A) _ x _ (fun i => qq166 (qq183.run (qq187.run i))) qq250 (@Rep.reidx _ _ _ x _
                            (@Rep.reidx _ _ _ x qq166 qq167 qq183) qq187) :); have qq252 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Sea A) (Sea A) qq108 x) _ qq251 :); have qq253 := (@Transfer.Prog.models_push qq187.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq103 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) qq10 Transfer.Prog.empty Reed) qq24) (ieval qq108 x) (fun i => ⟨⟨PUnit.unit, (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))) × Fin (qq4
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run
                            (qq187.run i))))))))))⟩, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))))) → Bool⟩) (fun i r x => w (Ports.key (qq40 (qq130.run (qq135.run (qq145.run
                            (qq165.run (qq183.run (qq187.run i))))))) (qq166 (qq183.run (qq187.run i)) r))) qq216 qq252 :); have qq254 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Reed _ r _ (fun i => qq184 (qq187.run i)) qq253
                            (@Rep.reidx _ _ _ r qq184 qq185 qq187) :); have qq255 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Reed qq24 (ieval qq108 x) r) _ qq254 :); have qq256 := (@Transfer.Prog.models_push qq187.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) qq10 Transfer.Prog.empty A) Bit) qq243 (fun i => ⟨⟨PUnit.unit, qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i)))))))))⟩, Bool⟩) (fun i x => w
                            (Ports.key (qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run (qq187.run i))))))) (qq166 (qq183.run (qq187.run i)) (qq184 (qq187.run i))))) qq239 qq255 :); have qq257 := (Transfer.Prog.models_push _
                            (fun ρ => ρ.1.1.2) A _ qq186 _ qq188 qq256 qq189 :); have qq258 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A Bit qq243 qq186) _ qq257 :); have qq259 := (Transfer.tr_eq _ _ (ieval qq202 qq186)
                            (ieval qq243 qq186) _ _ qq242 qq258 :); (Transfer.tr_arrow _ _ _ _ qq199 qq259 :) :); have qq261 := (@Transfer.tr_all qq183.stage A (fun i => qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run
                            (qq165.run (qq183.run i))))))))) (fun (i : NSA.Obj.El A) => Membership.mem (γ := NSA.Obj.El (HFinset A)) {fst p} i → ieval qq202 i = ieval qq243 i) (fun (i : ShelfModel.Sample) (i_1 : qq8 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) => Membership.mem (γ := Finset (qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run i)))))))))) {Ports.a (qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))} i_1 → DFunLike.coe (F := ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run
                            (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) ≃ ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool)) (α := (Fin (qq2 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) (β := fun (x : (Fin (qq2
                            (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin
                            (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) =>
                            (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run i)))))))) → Bool) (Equiv.arrowCongr (Equiv.refl ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run
                            (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))))) (Equiv.arrowCongr (qq136 (qq145.run
                            (qq165.run (qq183.run i)))) (Equiv.refl Bool))) (DFunLike.coe (F := ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) ≃ ((Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run
                            (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run
                            (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool)) (β := fun (x : (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run
                            (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run
                            (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) => (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run
                            (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) (qq34 (qq36.run (qq39.run (qq130.run (qq135.run
                            (qq145.run (qq165.run (qq183.run i)))))))) (qq166 (qq183.run i)) : (Fin (qq2 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) × Fin (qq4 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))))) × Fin (qq6 (qq33.run (qq36.run (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i))))))))) → qq8 (qq33.run (qq36.run
                            (qq39.run (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))))) → Bool) (qq184 i) i_1 = w (Ports.key (qq40 (qq130.run (qq135.run (qq145.run (qq165.run (qq183.run i)))))) (qq166 (qq183.run i)
                            (qq184 i)))) (@Rep.reidx _ qq10 _ A _ (@Rep.reidx _ qq10 _ A _ (@Rep.reidx _ qq10 _ A _ (Rep.reidx (Rep.reidx qq58 qq130) qq135) qq145) qq165) qq183) qq260 :); have qq265 := (fun (qq262 : ShelfModel.Sample) =>
                            have qq263 := (qq131 (qq135.run (qq145.run (qq165.run (qq183.run qq262)))) :); (qqq0 _ _ _ qq263 _ (qq146 (qq165.run (qq183.run qq262))) (qq166 (qq183.run qq262)) (qq184 qq262) :) :);
                            (Transfer.doneBase qq183.stage _ (Transfer.finish _ _ qq261 qq265) :) :); (Transfer.discharge _ _ Reed _ _ qq182 qq267 :) :); (Transfer.discharge _ _ (Sea A) _ _ qq164 qq268 :) :);
                            (Transfer.dischargeProof _ _ _ e _ qq144 qq269 :) :); (Transfer.discharge _ _ (HPerm A) _ _ qq134 qq270 :) :); (Transfer.dischargeProof _ _ _ k _ qq129 qq271 :) :); (Transfer.discharge _ _ (Pier A) _ _
                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq10 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq10 _ A _ (Rep.reidx qq9 qq33) qq36))) qq272 :) :);
                            (Transfer.discharge _ _ _ _ _ (Rep.reidx qq9 qq33) qq274 :) :); (Transfer.discharge _ _ (HPerm (Sea A)) _ _ qq32 qq276 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq278 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq280 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq282 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq284 :)
                          exact Transfer.doneClose _ _ qq286); rename_i qqc0; clear A qqc0 X f p h q i tone k g e l d x r; intro capture capture capture A q i p k g e x r)
      simp [Equiv.arrowCongr_apply,← e] at k ⊢
      exact k ..
    rw [v] at d; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qqi1
                  have qq2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                  have qq3 := @Scale.instSmallProdObj _ _ _ qq2 instSmallRootSheet
                  have qq4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                  have qq5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq4)
                  have qq6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq3 qq5)
                  have qq7 := @tape_nonempty A Reed
                  let qq8 := d2 (fun x => X {i} (HEquiv.eval q x)) fun x => X {fst p} (ieval (castForm p w) x)
                  have qq9 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999960 rfl
                  have qq10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let qq11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq10 }
                  let qq12 := Tropic.Step.one qq11
                  have qq13 := @Iff.mp _ (¬Tropic.Cmp qq11 (Q 5) (Q 509999960) qq12) (@Iff.refl _) (Q_gap qq9)
                  have qq14 := Tropic.Step.cmp_link qq11 (Scale.v wave) (Q 509999960) qq12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq13)
                  let qq15 := Scale.v pebble
                  let qq16 := Tropic.Step.cost qq11 qq15
                  have qq17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let qq18 := Tropic.Op.sub qq11 2 qq15
                  let qq19 : (Tropic.Basis qq11) := { base := 11, env := Tropic.fork qq11 2 (Tropic.fork qq11 0 (fun h => qq16) (Tropic.fork qq11 1 (fun h => qq12) fun h => qq15)) (Tropic.fork qq11 4 (Tropic.fork qq11 3 (fun h =>
                    Q 509999960) fun h => Scale.R.val (qq8 / m)) (Tropic.fork qq11 5 (fun h => 2) fun h => qq18)) }
                  have qq20 := Tropic.spot_intro qq11 qq19 3 (Q 509999960) 11 rfl rfl
                  let qq21 := Tropic.Mag.join qq11 (Q 5) (Scale.v wave)
                  have qq22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq11 qq21)
                  have qq23 := Tropic.Mag.weak _ _ _ _ _ _ qq20 _ _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ qq13) qq22
                  have qq24 := Tropic.checked qq11 qq19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                  have qq25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) _ _ qq20 qq13 qq14 _ qq23 qq24
                  have qq29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl)
                  have qq30 := Tropic.Mag.ofUnit _ _ qq21 _ (Tropic.Mag.negUnit _ _ _ qq29)
                  let qq32 := Tropic.Step.two qq11
                  have qq33 := Tropic.Mag.ofUnit _ _ (Scale.v wave) _ (Tropic.Mag.negUnit _ _ _ qq29)
                  have qq36 := fun (qq34 : Tropic.Good qq11 false false qq16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq34)
                  have qq44 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.rzPlus qq11 qq19 _ (@Tropic.Lin.rscale qq11 qq19 _ _ (@Tropic.spot_intro qq11 qq19 5 _ 11 rfl rfl) qq12 _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) 1 2
                    (@Tropic.Op.castRow qq11 2)) _ (@Tropic.Lin.radd qq11 qq19 qq18 _ (@Tropic.spot_intro qq11 qq19 6 qq18 11 rfl rfl) qq15 _ (Tropic.spot_intro qq11 qq19 2 qq15 11 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq19 5 _ 11 rfl rfl)
                    (@Tropic.Op.subRow qq11 _ qq15)))
                  have qq46 := @Iff.mp _ (Tropic.Good qq11 true true qq18) (Tropic.Op.leSub qq11 2 qq15) (Scale.two_le (QS 5))
                  have qq47 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq11 qq19 6 qq18 11 rfl rfl) qq46
                  have qq50 := fun (qq43 : ¬Tropic.Promo qq11 true qq12 qq15) => have qq45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 2 qq15 11 rfl rfl) qq43 :); have qq48 := (Tropic.Lin.plus qq11 qq19 true qq12
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) qq45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) qq47 :);
                    (Tropic.Lin.finish qq11 qq19 true qq12 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ qq44 _ qq48) 1
                       (@Tropic.checked qq11 qq19 _ 11 rfl rfl) (Tropic.Step.pos_one qq11) :)
                  have qq51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq50)
                  have qq52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq11 qq21)
                  have qq53 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 2 qq15 11 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq32 _ _ qq51 qq14) qq52
                  have qq59 := fun (qq1 : ¬Small pebble m qq8) => have qq27 := (fun (qq26 : ¬Tropic.Cmp qq11 qq15 qq12 (Scale.R.val (qq8 / m))) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq26) :); have qq28 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction qq27) qq14 :); have qq41 := (fun (qq31 : Tropic.Cmp qq11 qq32 qq16 qq12) => have qq37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 0 qq16 11 rfl rfl) _ _
                    (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) qq31 qq36 (Tropic.Mag.twoMark qq11 (Scale.v wave)) :); have qq38 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq11 qq19 0 qq16 11 rfl rfl) _
                    (Tropic.Mag.plus _ _ _ _ qq33 _ qq37) (@Tropic.checked qq11 qq19 _ 11 rfl rfl) :); have qq39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) _ _
                    (@Tropic.spot_intro qq11 qq19 4 _ 11 rfl rfl) (Classical.byContradiction qq27) qq14 qq38 :); have qq40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq11 qq19 4 _ 11 rfl rfl) _ _
                    (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) qq28 _ qq39 (@Tropic.checked qq11 qq19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq40 :) :);
                    have qq42 := (Tropic.Mag.weak qq11 qq19 qq21 qq32 qq16 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro qq11 qq19 0 qq16 11 rfl rfl) qq15 (Tropic.Pack.spot (Nat.pow 11 2))
                    (Tropic.spot_intro qq11 qq19 2 qq15 11 rfl rfl) (Tropic.Step.cost_ub _ _ qq41) qq36 (Tropic.Mag.twoMark qq11 qq21) :); have qq54 := (Tropic.Mag.plus _ _ _ _ qq30 _ (Tropic.Mag.plus _ _ _ _ qq42 _ qq53) :);
                    have qq55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq11 qq19 0 qq16 11 rfl rfl) _ qq54 (@Tropic.checked qq11 qq19 _ 11 rfl rfl) :); have qq56 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq19 4 _ 11 rfl rfl) (Classical.byContradiction qq27) qq14 qq55 :); have qq57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (@Tropic.spot_intro qq11 qq19 4 _ 11 rfl rfl) _ _ (Tropic.spot_intro qq11 qq19 1 qq12 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) qq28 _ qq56 (@Tropic.checked qq11 qq19 _ 11 rfl rfl) :);
                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq25 qq57) :)
                  exact Classical.byContradiction qq59)
  constructor <;> apply mark_near (by linarith only)
  · exact d
  · rwa [d2_sym]

theorem hush (two : Two V) : h.note Trio.g Trio.high ≤ ⊥ := by
  have l : Legal X := h.lx
  apply Trio.stop
  · intro x y z w
    exact ⟨Shoal.fano two x.1 y.1 z.1 w.1,Shoal.dual two x.2 y.2 z.2 w.2⟩
  · exact fun _ _ _ => mark_antitone
  · intro w x y z b k t s sl ts
    obtain ⟨q,i,j,_⟩ := beam p _ _ _ b
    refine (h.tone (Pier.xor p i j k) t).2.trans ((h.first _ _ ?_).trans
      ((h.braided q _).trans ((h.over q _ (s+strip) ?_).trans ?_)))
    · unfold strip; unfold Trio.low at sl; linarith only [sl,ts]
    · unfold upcost strip; linarith only [ts]
    · simpa using sup_le_sup (h.tone i (s+strip)).1 (h.tone j (s+strip)).1
  · intro x y z b
    obtain ⟨q,j,r,i⟩ := beam p y z x (fun a c l g e => b a c e l g)
    have d : strip ≤ Trio.low - strip := by norm_num [strip,Trio.low]
    have d' : strip ≤ Trio.low - strip - upcost := by norm_num [strip,Trio.low,upcost]
    exact (inf_le_inf ((h.tone i _).2.trans (h.anti _ _ d))
      ((sup_le ((h.tone j _).2.trans (h.first q _ d))
          ((h.tone r _).2.trans (h.second q _ d))).trans
        (h.anti _ _ d'))).trans (h.q3.reindex (lx := by exact fun I => Plot.app (l I) (legal_auto {thd p} I)) (ly := by exact fun I => Plot.app (l I) (legal_auto (pair p) I)) q).disj

omit h in
set_option maxHeartbeats 4000000 in
theorem loud_bound (x y : V.Flag) (light : y.Within (-strip) strip)
    (r : G.R) :
    x.excess y 1 ≤ 2*r^2* ((x.cut (9/10)).leak ⊥ + (⊤ : V.Sub).leak (x.cut (-(9/10)))) +
      2*x.excess y r := by
  unfold Flag.excess; (suffices q0 : ∀ (x9 : NSA.Obj.El (fixed ℝ)), ∀ (x10 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x9) → (Scale.Mod G x10) → (-strip ≤ x10 ∧ x10 ≤ strip) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (max (x9 + -1 - x10) 0 ^ 2 + max
                         (x10 + -1 - x9) 0 ^ 2) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (2 * Scale.R.val r ^ 2)
                         (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (9 / 10 ≤ x9 ∧ ¬False) (@instDecidableAnd (9 / 10 ≤ x9) (¬False) (Classical.propDecidable
                         (9 / 10 ≤ x9)) (@instDecidableNot False (Classical.propDecidable False))) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (True ∧ ¬-(9 / 10) ≤ x9) (@instDecidableAnd True (¬-(9 / 10) ≤ x9) (Classical.propDecidable True)
                         (@instDecidableNot (-(9 / 10) ≤ x9) (Classical.propDecidable (-(9 / 10) ≤ x9)))) 1 0))) (2 * (max (x9 + -Scale.R.val r - x10) 0 ^ 2 + max (x10 + -Scale.R.val r - x9) 0 ^ 2))) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := Stage.Eval.tail (@Stage.Eval.x G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y)) (Stage.Scalar.neg (@Stage.scalar_default G 1))
                          have q2 := Stage.Eval.tail (@Stage.Eval.y G κ C V x y (stageOf x y)) (@Stage.Eval.x G κ C V x y (stageOf x y)) (Stage.Scalar.neg (@Stage.scalar_default G 1))
                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q4 := Stage.Scalar.mul (@Stage.scalar_default G 2) (Stage.Scalar.pow (@Stage.scalar_default G r) 2)
                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
                          have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have q7 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) (9 / 10)
                          have q8 := Stage.Mark.leak q7 (@Stage.Mark.bot G κ C V x y (stageOf x y))
                          have q9 := Stage.Eval.cut (@Stage.Eval.x G κ C V x y (stageOf x y)) (-(9 / 10))
                          have q10 := Stage.Mark.leak (@Stage.Mark.top G κ C V x y (stageOf x y)) q9
                          have q11 := Stage.Val.mul_l (@Stage.Val.add G κ C V x y _ _ _ _ _ (@Stage.Eval.tail G κ C V x y _ x y _ _ (@Stage.Eval.x G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _
                            (@Stage.Scalar.neg G r _ (@Stage.scalar_default G r))) (@Stage.Eval.tail G κ C V x y _ y x _ _ (@Stage.Eval.y G κ C V x y (stageOf x y)) (@Stage.Eval.x G κ C V x y (stageOf x y)) _ _ (@Stage.Scalar.neg G r _
                            (@Stage.scalar_default G r)))) (@Stage.scalar_default G 2)
                          have q12 := Stage.Val.add (Stage.Val.mul_l (Stage.Val.add q8 q10) q4) q11
                          have q13 := Stage.usingHyp _ (Stage.le (Stage.Val.add q1 q2) q12) (@Stage.Two.hyp G κ C V x y _ _ _ (@Stage.Eval.within_iff G κ C V x y _ y _ (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _)) light
                          have q14 := @id (∀ (x23 : NSA.Obj.El (fixed ℝ)), ∀ (x24 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x23) → (Scale.Mod G x24) → (-strip ≤ x24 ∧ x24 ≤ strip) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El
                            (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                            (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x23 (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1))) x24) 0) 2) (@HPow.hPow (NSA.Obj.El
                            (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                            (NSA.Obj.El (fixed ℝ)) _ x24 (@Neg.neg (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1))) x23) 0) 2)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El
                            (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val r ^ 2)) (@HAdd.hAdd (NSA.Obj.El
                            (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (9 / 10 ≤ x23 ∧ ¬False) (@instDecidableAnd (9 / 10 ≤ x23) (¬False) _ (@instDecidableNot False
                            (Classical.propDecidable False))) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (True ∧ ¬-(9 / 10) ≤ x23) (@instDecidableAnd True (¬-(9 / 10) ≤ x23) (Classical.propDecidable True) _) 1 0))) (@HMul.hMul (NSA.Obj.El (fixed ℝ))
                            (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (max (x23 + -Scale.R.val r - x24) 0 ^ 2 + max (x24 + -Scale.R.val r - x23) 0 ^ 2))) :) q0
                          exact Stage.finish _ q13 q14))
  intro u v _ _ hv
  unfold strip at hv
  have f (x y : ℝˢ) :
      max (x + -1 - y) 0 ^2 ≤ 2*r.val^2 + 2*max (x + -r.val - y) 0 ^2 := by
    rcases le_total (x + -1 - y) 0 with h|h
    · rw [max_eq_right h]; (set_option backward.isDefEq.respectTransparency false in
                            let q2 := fixed ℝ
                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q4 := max (x + -Scale.R.val r - y) 0
                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q6 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                            have q7 := @Cash.Proof.epsL (NSA.Obj.El q2) q6 Cash.Proof.eps
                            have q8 := @Cash.Proof.preB _ q6 (Scale.R.val r) _ _ _ 1 1 q7
                            have q9 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                            have q10 := @Cash.Proof.normPowOne _ q6 _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q6)
                            have q11 := @Cash.Proof.powDouble _ q6 _ _ _ _ q10 (@Cash.Proof.mzl (NSA.Obj.El q2) q6 Cash.Proof.z)
                            have q12 := @Cash.Proof.normAtom (NSA.Obj.El q2) q6 (Scale.R.val r)
                            have q13 := @Cash.Proof.powDouble _ q6 _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q12) q9
                            let q14 := Cash.Proof.pre (Scale.R.val r) (nat_lit 2) Cash.Proof.eps
                            have q15 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q6 q14) rfl
                            have q16 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q6 2) q13 q15
                            have q17 := @Cash.Proof.normPowOne (NSA.Obj.El q2) q6 q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (@Cash.Proof.normAtom (NSA.Obj.El q2) q6 q4)
                            have q18 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB _ q6 q4 _ _ _ 1 1 q7) (@Eq.refl Bool true)
                            let q19 := Cash.Proof.pre q4 (nat_lit 2) Cash.Proof.eps
                            have q20 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q6 q19) (@Eq.refl Bool true)
                            have q21 := @Cash.Proof.normMul _ q6 _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q6 2) (@Cash.Proof.powDouble _ q6 _ _ _ _ q17 q18) q20
                            let q22 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q19
                            have q23 := @Cash.Proof.ajs (NSA.Obj.El q2) q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14) q22
                            have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q6 q19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have q25 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q6 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            let q26 := Cash.Proof.leaf ⟨0, 2, 0⟩ q19
                            have q27 := @Cash.Proof.both (NSA.Obj.El q2) q6 q22 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14) q26 (Cash.Proof.leaf ⟨0, 2, 0⟩ q14) Cash.Proof.z Cash.Proof.z Cash.Proof.z q24 q25 (@Cash.Proof.azl
                              (NSA.Obj.El q2) q6 Cash.Proof.z)
                            have q28 := @Cash.Proof.normNeg _ q6 _ _ _ (@Cash.Proof.normAdd _ q6 _ _ _ _ _ q16 q21 q23) q27
                            have q29 := @Cash.Proof.azl (NSA.Obj.El q2) q6 (Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 2, 0⟩ q14))
                            have q31 := @Cash.Proof.hpos (NSA.Obj.El q2) q6 (⟨1, 0, 1⟩) rfl
                            have q32 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q6 q19) (@Eq.refl Bool true)
                            have q33 := @Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q6 q14) rfl
                            let q34 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q19
                            let q35 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q14
                            have q36 := @Cash.Proof.mulL _ q6 _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj (NSA.Obj.El q2) q6 q34 q35)
                            have q37 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q38 := @Cash.Proof.left0 (NSA.Obj.El q2) q6 q34 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) Cash.Proof.z q35 q37 (@Cash.Proof.azl (NSA.Obj.El q2) q6 q35)
                            have q40 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q42 := fun (q1 : (¬0 ^ 2 ≤ 2 * Scale.R.val r ^ 2 + 2 * q4 ^ 2 :)) => have q30 := (@Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ q6 _ _ _ _ _ q11 q28 q29)
                              (@Cash.Proof.negLE _ _ _ _ q1) :); have q39 := (@Cash.Proof.hadd _ q6 Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hmul _ q6 _ _ _ _ _ q30 q31 q36) (@Cash.Proof.hsq _ q6 _ _ q18) q38 :);
                              have q41 := (@Cash.Proof.hadd _ q6 _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hsq _ q6 _ _ q9) q39 q40 :); (@Cash.Proof.hfalse _ q6 q41 :)
                            exact Classical.byContradiction q42)
    rw [max_eq_left h]
    linarith only [pow_le_pow_left₀ h
      (show x + -1 - y ≤ r.val + max (x + -r.val - y) 0 by (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            have q3 := @Cash.Rules.max_rule (NSA.Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q2 }) (x + -Scale.R.val r - y) 0
                                                            have q7 := fun (q1 : ¬x + -1 - y ≤ Scale.R.val r + max (x + -Scale.R.val r - y) 0) =>
                                                              have q4 : ((x + -Scale.R.val r - y) : (NSA.Obj.El (fixed ℝ))) ≤ (max (x + -Scale.R.val r - y) 0) := ((And.left q3) :);
                                                              have q5 : ((Scale.R.val r + max (x + -Scale.R.val r - y) 0) : (NSA.Obj.El (fixed ℝ))) < (x + -1 - y) := ((not_le.mp q1) :);
                                                              (lt_irrefl _ (by linear_combination q4 + q5 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                            exact Classical.byContradiction q7)) 2,
      sq_nonneg (r.val - max (x + -r.val - y) 0)]
  rw [mul_add,mul_add,add_add_add_comm]
  apply add_le_add <;> simp <;> split
  · simpa using f u v
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := fixed ℝ
     let q3 := u + -1 - v
     let q4 := max q3 0
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := max (u + -Scale.R.val r - v) 0
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q8 }
     let q10 := max q3 0
     let q11 := Cash.Proof.pre v 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 v) q12
     have q14 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q9) q14
     have q16 := @Cash.Proof.ajs (NSA.Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 u) q15 q16
     let q18 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps))
     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q20 := Cash.Proof.normSub _ _ _ _ _ q17 q13 (@Cash.Proof.aj (NSA.Obj.El q2) q9 q18 q19)
     let q21 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q22 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 q4) q22
     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     let q25 := Cash.Proof.node q18 q24
     have q26 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q9 q18 q24) (@Cash.Proof.aj (NSA.Obj.El q2) q9 q25 q19)
     have q28 := fun (q7 : q10 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q23 q26) q7
     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q9) q23 (@Cash.Proof.azl (NSA.Obj.El q2) q9 q24)
     have q32 := fun (q29 : q10 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q29
     have q33 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q9 q3 0)
     have q35 := @Cash.Proof.hpos (NSA.Obj.El q2) q9 (⟨1, 0, 0⟩) rfl
     have q36 := @Cash.Proof.hpos (NSA.Obj.El q2) q9 (⟨99, 0, 999⟩) rfl
     have q37 := @Cash.Proof.epsL (NSA.Obj.El q2) q9 Cash.Proof.eps
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 999⟩) (⟨99, 0, 999⟩) q37 rfl
     have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
     have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q37 rfl
     have q42 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q9 10) q41
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) q37 rfl
     have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q9 9) q42 q43
     have q45 := Eq.trans (@Cash.Rules.div_rule (NSA.Obj.El q2) q9 9 10) q44
     have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 u) q46
     let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)
     have q49 := @Cash.Proof.aj (NSA.Obj.El q2) q9 (Cash.Proof.leaf ⟨9, 0, 9⟩ Cash.Proof.eps) q48
     have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q45 q47 q49) (Cash.Proof.negLE _ _ _ qi1)
     have q51 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q9 Cash.Proof.eps (⟨99, 0, 999⟩) (⟨9, 0, 9⟩) (⟨999, 0, 999⟩) rfl
     have q52 := @Cash.Proof.aj (NSA.Obj.El q2) q9 (Cash.Proof.leaf ⟨999, 0, 999⟩ Cash.Proof.eps) q48
     have q53 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q36 q38) q50 (Cash.Proof.right0 _ _ _ _ _ q51 q52)
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q9) (@Cash.Proof.azl _ _ _))
       (@Cash.Proof.azr _ _ _)) (And.left q33)
     have q55 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q53 q54 (@Cash.Proof.aj _ _ _ _)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q37 rfl
     have q57 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q9 1000) q56
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) q37 rfl
     have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q9) q57 q58
     have q60 := Eq.trans (@Cash.Rules.div_rule (NSA.Obj.El q2) q9 1 1000) q59
     have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 Cash.Proof.eps (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
     have q62 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 Cash.Proof.eps (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
     have q63 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q60 q61) q62
     have q64 := @Cash.Proof.ajs (NSA.Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 999⟩ Cash.Proof.eps)
     have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 v) q63 q64
     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (And.left hv)
     have q67 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q9 Cash.Proof.eps (⟨999, 0, 999⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) rfl
     have q68 := @Cash.Proof.aj (NSA.Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48
     let q69 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48
     let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q71 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q67 q68) (@Cash.Proof.aj (NSA.Obj.El q2) q9 q69 q70)
     have q72 := @Cash.Proof.aj (NSA.Obj.El q2) q9 (Cash.Proof.node q69 q70) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
     have q73 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q55 q66 (Cash.Proof.right0 _ _ _ _ _ q71 q72)
     have q74 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q46 (@Cash.Proof.azl (NSA.Obj.El q2) q9 Cash.Proof.z)
     have q76 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q77 := @Cash.Proof.both (NSA.Obj.El q2) _ q18 q24 q69 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q75 q76 (@Cash.Proof.azl (NSA.Obj.El q2) q9 Cash.Proof.z)
     have q78 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q79 := @Cash.Proof.both (NSA.Obj.El q2) _ q25 q19 (Cash.Proof.node q69 q70) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q77 q78 (@Cash.Proof.azl (NSA.Obj.El q2) q9 Cash.Proof.z)
     have q81 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q25 q19)) => have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q73 q79 :); (Cash.Proof.hfalse q80 :)
     have q82 := Or.resolve_left (Or.imp q28 q32 (And.right q33)) q81
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q9 q21) (@Eq.refl Bool true)
     have q84 := @Cash.Proof.heqMul (NSA.Obj.El q2) _ q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 q82 q83
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q4 _ _ _ 1 1 q37) rfl
     let q86 := Cash.Proof.pre q4 2 Cash.Proof.eps
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q9 q86) (@Eq.refl Bool true)
     have q88 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q84 q85) q87
     have q89 := @Cash.Proof.normPowOne (NSA.Obj.El q2) _ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 q6)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q6 _ _ _ 1 1 q37) (@Eq.refl Bool true)
     let q91 := Cash.Proof.pre q6 2 Cash.Proof.eps
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q9 q91) (@Eq.refl Bool true)
     have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q9 2) (Cash.Proof.powDouble _ _ _ _ q89 q90) q92
     have q94 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q9) q93 (@Cash.Proof.azl _ _ _)
     have q95 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q91 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q96 := @Cash.Proof.normNeg (NSA.Obj.El q2) _ (0 + 2 * q6 ^ 2 :) (Cash.Proof.leaf ⟨2, 0, 0⟩ q91) (Cash.Proof.leaf ⟨0, 2, 0⟩ q91) q94 q95
     have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.powDouble _ _ q4 1 q70 _ (@Cash.Proof.normPowOne _ _ q4 q70 (@Cash.Proof.normAtom (NSA.Obj.El q2) q9 q4)) q85) q96 (@Cash.Proof.aj _ _ _ _)
     have q99 := @Cash.Proof.hpos (NSA.Obj.El q2) q9 (⟨2, 0, 0⟩) rfl
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q9 q91) (@Eq.refl Bool true)
     have q101 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q90) q99 q100
     have q102 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q91 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q103 := @Cash.Proof.azr (NSA.Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
     have q105 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q9 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q107 := fun (q1 : (¬q4 ^ 2 ≤ 0 + 2 * q6 ^ 2 :)) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q97 (@Cash.Proof.negLE _ _ _ _ q1) :); have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q98 q101
       (Cash.Proof.left1 _ _ _ _ _ q102 q103) :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q104 q105 :); (Cash.Proof.hfalse q106 :)
     exact Classical.byContradiction q107)
  · simpa using f v u
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := fixed ℝ
     let q3 := v + -1 - u
     let q4 := max q3 0
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := max (v + -Scale.R.val r - u) 0
     let q7 := 0 + 2 * q6 ^ 2
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : (Cash.Proof.Setup (NSA.Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q9 }
     let q11 := max q3 0
     let q12 := Cash.Proof.pre u 1 Cash.Proof.eps
     have q13 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 u) q13
     have q15 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q10) q15
     let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
     let q18 : (NSA.Obj.El q2) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
     have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 v) q16 (@Cash.Proof.ajs (NSA.Obj.El q2) q10 q17 q18)
     have q20 := @Cash.Proof.aj (NSA.Obj.El q2) q10 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
     let q21 := Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
     have q22 := Cash.Proof.left0 _ _ _ _ _ q20 (@Cash.Proof.aj (NSA.Obj.El q2) q10 q21 q17)
     let q23 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 q4) q24
     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     let q27 := Cash.Proof.node q21 q26
     have q28 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (NSA.Obj.El q2) q10 q21 q26) (@Cash.Proof.aj (NSA.Obj.El q2) q10 q27 q17)
     have q29 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q14 q22) q25 q28
     have q31 := fun (q8 : q11 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q8
     have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q10) q25 (@Cash.Proof.azl (NSA.Obj.El q2) q10 q26)
     have q35 := fun (q32 : q11 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q32
     have q36 := And.right (@Cash.Rules.max_rule (NSA.Obj.El q2) q10 q3 0)
     have q38 := @Cash.Proof.hpos (NSA.Obj.El q2) q10 (⟨1, 0, 0⟩) rfl
     have q39 := @Cash.Proof.hpos (NSA.Obj.El q2) q10 (⟨99, 0, 999⟩) rfl
     have q40 := @Cash.Proof.epsL (NSA.Obj.El q2) q10 Cash.Proof.eps
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99, 0, 999⟩) (⟨99, 0, 999⟩) q40 rfl
     have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q10)
       (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q36)
     have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q39 q41) q42 (@Cash.Proof.aj _ _ _ _)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q40 rfl
     have q45 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q10 1000) q44
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) q40 rfl
     have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (NSA.Obj.El q2) q10) q45 q46
     have q48 := Eq.trans (@Cash.Rules.div_rule (NSA.Obj.El q2) q10 1 1000) q47
     have q49 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 v) q49
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
     have q52 := @Cash.Proof.aj (NSA.Obj.El q2) q10 (Cash.Proof.leaf ⟨1, 0, 999⟩ Cash.Proof.eps) q51
     have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q48 q50 q52) (And.right hv)
     have q54 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
     have q55 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q40 rfl
     have q57 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q10 10) q56
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) q40 rfl
     have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q10 9) q57 q58
     have q60 := Eq.trans (@Cash.Rules.div_rule (NSA.Obj.El q2) q10 9 10) q59
     have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 Cash.Proof.eps (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) rfl
     have q62 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 Cash.Proof.eps (⟨0, 9, 9⟩) (⟨9, 0, 9⟩) rfl
     have q63 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q60 q61) q62
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q65 := @Cash.Proof.ajs (NSA.Obj.El q2) q10 q64 (Cash.Proof.leaf ⟨9, 0, 9⟩ Cash.Proof.eps)
     have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 u) q63 q65
     have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (Cash.Proof.negLT _ _ _ qi1)
     have q68 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q10 Cash.Proof.eps (⟨1, 0, 999⟩) (⟨9, 0, 9⟩) (⟨901, 0, 999⟩) rfl
     have q69 := @Cash.Proof.aj (NSA.Obj.El q2) q10 (Cash.Proof.leaf ⟨901, 0, 999⟩ Cash.Proof.eps) q64
     have q70 := @Cash.Proof.aj (NSA.Obj.El q2) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨901, 0, 999⟩ Cash.Proof.eps) q64) q51
     have q71 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q68 q69) q70
     have q72 := @Cash.Proof.aLeaf (NSA.Obj.El q2) q10 Cash.Proof.eps (⟨99, 0, 999⟩) (⟨901, 0, 999⟩) (⟨1, 0, 0⟩) rfl
     have q73 := @Cash.Proof.aj (NSA.Obj.El q2) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q64
     let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q64
     let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q76 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q72 q73) (@Cash.Proof.aj (NSA.Obj.El q2) q10 q74 q75)
     let q77 := Cash.Proof.node q74 q75
     have q78 := Cash.Proof.right0 _ _ _ _ _ q76 (@Cash.Proof.aj (NSA.Obj.El q2) q10 q77 q51)
     have q79 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q43 (Cash.Proof.hadd _ _ _ _ _ q53 q67 q71) q78
     have q80 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl (NSA.Obj.El q2) q10 Cash.Proof.z)
     have q83 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q84 := @Cash.Proof.both (NSA.Obj.El q2) _ q21 q26 q74 q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q83 (@Cash.Proof.azl (NSA.Obj.El q2) q10 Cash.Proof.z)
     have q85 := @Cash.Proof.both (NSA.Obj.El q2) _ q27 q17 q77 q51 Cash.Proof.z Cash.Proof.z Cash.Proof.z q84 q49 (@Cash.Proof.azl (NSA.Obj.El q2) q10 Cash.Proof.z)
     have q87 := fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q27 q17)) => have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q79 q85 :); (Cash.Proof.hfalse q86 :)
     have q88 := Or.resolve_left (Or.imp q31 q35 (And.right q36)) q87
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q10 q23) (@Eq.refl Bool true)
     have q90 := @Cash.Proof.heqMul (NSA.Obj.El q2) _ q26 q18 q75 q88 q89
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q4 _ _ _ 1 1 q40) rfl
     let q92 := Cash.Proof.pre q4 2 Cash.Proof.eps
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q10 q92) (@Eq.refl Bool true)
     have q94 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q90 q91) q93
     have q95 := @Cash.Proof.normPowOne (NSA.Obj.El q2) _ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 q6)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q6 _ _ _ 1 1 q40) (@Eq.refl Bool true)
     let q97 := Cash.Proof.pre q6 2 Cash.Proof.eps
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (NSA.Obj.El q2) q10 q97) (@Eq.refl Bool true)
     have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (NSA.Obj.El q2) q10 2) (Cash.Proof.powDouble _ _ _ _ q95 q96) q98
     have q100 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero (NSA.Obj.El q2) q10) q99 (@Cash.Proof.azl _ _ _)
     have q101 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q97 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q102 := @Cash.Proof.normNeg (NSA.Obj.El q2) _ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q97) (Cash.Proof.leaf ⟨0, 2, 0⟩ q97) q100 q101
     have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.powDouble _ _ q4 1 q75 _ (@Cash.Proof.normPowOne _ _ q4 q75 (@Cash.Proof.normAtom (NSA.Obj.El q2) q10 q4)) q91) q102 (@Cash.Proof.aj _ _ _ _)
     have q105 := @Cash.Proof.hpos (NSA.Obj.El q2) q10 (⟨2, 0, 0⟩) rfl
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (NSA.Obj.El q2) q10 q97) (@Eq.refl Bool true)
     have q107 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q96) q105 q106
     have q108 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q97 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q109 := @Cash.Proof.azr (NSA.Obj.El q2) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q92)
     have q111 := @Cash.Proof.cLeaf (NSA.Obj.El q2) q10 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q113 := fun (q1 : (¬q4 ^ 2 ≤ q7 :)) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q103 (@Cash.Proof.negLE _ _ _ q7 q1) :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q104 q107
       (Cash.Proof.left1 _ _ _ _ _ q108 q109) :); have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q110 q111 :); (Cash.Proof.hfalse q112 :)
     exact Classical.byContradiction q113)

set_option maxHeartbeats 4000000 in
theorem impossible (two : Two V) (loud : Loud X m) : False := by
  have l : Legal X := h.lx
  obtain ⟨q,i,_⟩ := beam p Trio.g Trio.b Trio.c (by decide)
  have v : h.traceCut {fst p} q (9/10) ≤ ⊥ :=
    (h.tone i (9/10)).1.trans
      ((show h.note Trio.g (9/10-strip) ≤ h.note Trio.g Trio.high
        from mark_antitone (by norm_num [Trio.high,strip])).trans (h.hush two))
  obtain ⟨a,b⟩ := mark_bot.mp v
  let r := G.res (Q 2)/2
  have d : ex (X {fst p}) (X ∅) 1 ≤
      2*r^2 * (ravg (fun x => ((X {fst p} (q x)).cut (9/10)).leak ⊥)
        + ravg (fun x => (⊤ : V.Sub).leak ((X {fst p} (q x)).cut (-(9/10))))) +
      2*ex (X {fst p}) (X ∅) r := by
    unfold ex
    conv_lhs => rw [← ravg_equiv (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto {fst p} J)) ‹Plot x›)) (Plot.app
                                             (Plot.app (l J) (legal_auto ∅ J)) ‹Plot x›)) (legal_auto 1 J)) q _]
    conv_rhs => rhs; rhs; rw [← ravg_equiv (hf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto {fst p} J)) ‹Plot x›))
                                                       (Plot.app (Plot.app (l J) (legal_auto ∅ J)) ‹Plot x›)) (legal_auto r J)) q _]
    (suffices qqq0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.excess (X {fst p} (HEquiv.eval q i)) (X ∅ (HEquiv.eval q i)) 1 ≤ 2 * r ^ 2 * (Sub.leak ((X {fst p} (HEquiv.eval q i)).cut (9 / 10)) ⊥ + Sub.leak ⊤ ((X {fst p} (HEquiv.eval q i)).cut
       (-(9 / 10)))) + 2 * Flag.excess (X {fst p} (HEquiv.eval q i)) (X ∅ (HEquiv.eval q i)) r from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 _
        let qq4 : (Space.{1}) := internalSpace Dyn
        let qq6 : (NSA.Obj.El (HFinset A)) := {fst p}
        have qq11 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let qq12 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) q
        have qq19 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Sea A)) (qq3 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq7 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) qq6 qq1 :); have qq10 := (fun (qq8 : NSA.Obj.El qq1.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) q (qq2 qq8) :); have qq13 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ qq11 qq12 qq1) qq3 :);
          have qq14 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (l qq1) qq7) (fun i => HEquiv.eval q (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq10 qq13) :); have qq15 := (Plot.app (Plot.app (@Flag.legal_excess G κ C qq1) qq5) qq14 :);
          have qq16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ qq1 :); have qq17 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (l qq1) qq16) (fun i => HEquiv.eval q (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq10 qq13) :);
          (Plot.app (Plot.app qq15 qq17) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 qq1) :)
        let qq20 := Space.witness qq4
        have qq21 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq20 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X qq6 (HEquiv.eval q i))
          (X ∅ (HEquiv.eval q i)) 1) qq19
        have qq22 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have qq23 := @Scale.instSmallProdObj _ _ _ qq22 instSmallRootSheet
        have qq24 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have qq25 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq24)
        have qq26 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq23 qq25)
        have qq27 := @instHFiniteOfTestable _ qq26
        have qq28 := @tape_nonempty A Reed
        let qq29 := HDist.measure (HDist.unif (Sea A))
        have qq30 := @HMeasure.slim_of_testable _ qq29 qq26
        have qq31 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
        have qq32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq29) (fun i => Flag.excess (X qq6 (HEquiv.eval q i)) (X ∅ (HEquiv.eval q i)) 1) qq21
        have qq44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
        have qq45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have qq49 := fun (qq33 : Probe) (qq34 : NSA.Obj.El qq33.obj → NSA.Obj.El (Sea A)) (qq35 : Plot qq34) => have qq36 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq33 :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) qq6 qq33 :); have qq40 := (fun (qq38 : NSA.Obj.El qq33.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) q (qq34 qq38) :); have qq41 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2)
          (@legal_auto _ _ _ qq11 qq12 qq33) qq35 :); have qq42 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (l qq33) qq37) (fun i => HEquiv.eval q (qq34 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq40 qq41) :); have qq43 := (Plot.app (Plot.app
          (@Flag.legal_cut G κ C qq33) qq36) qq42 :); have qq46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (9 / 10) qq33 :); have qq47 := (Plot.app (Plot.app (@Sub.legal_leak G κ C qq33) qq36) (Plot.app qq43 qq46) :);
          have qq48 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) ⊥ qq33 :); (Plot.app qq47 qq48 :)
        have qq50 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq20 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ((X qq6 (HEquiv.eval q i)).cut (9 / 10)) ⊥) qq49
        have qq51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq29) (fun i => Sub.leak ((X qq6 (HEquiv.eval q i)).cut (9 / 10)) ⊥) qq50
        have qq66 := fun (qq52 : Probe) (qq53 : NSA.Obj.El qq52.obj → NSA.Obj.El (Sea A)) (qq54 : Plot qq53) => have qq55 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq52 :); have qq56 := (@legal_auto _ _ _
          (@Sub.instAllLegal G κ C V) ⊤ qq52 :); have qq57 := (Plot.app (Plot.app (@Sub.legal_leak G κ C qq52) qq55) qq56 :); have qq58 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) qq6 qq52 :); have qq61 := (fun
          (qq59 : NSA.Obj.El qq52.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) q (qq53 qq59) :); have qq62 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ qq11 qq12 qq52) qq54 :); have qq63 := (@Plot.app _ _ _ _ _ _ _ _
          (Plot.app (l qq52) qq58) (fun i => HEquiv.eval q (qq53 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq61 qq62) :); have qq64 := (Plot.app (Plot.app (@Flag.legal_cut G κ C qq52) qq55) qq63 :); have qq65 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℝ)) (-(9 / 10)) qq52 :); (Plot.app qq57 (Plot.app qq64 qq65) :)
        have qq67 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq20 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ⊤ ((X qq6 (HEquiv.eval q i)).cut (-(9 / 10)))) qq66
        have qq68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq29) (fun i => Sub.leak ⊤ ((X qq6 (HEquiv.eval q i)).cut (-(9 / 10)))) qq67
        have qq69 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have qq70 := Sums.mul_left _ (2 * r ^ 2 :) (Sums.add _ qq51 qq68)
        have qq85 := fun (qq71 : Probe) (qq72 : NSA.Obj.El qq71.obj → NSA.Obj.El (Sea A)) (qq73 : Plot qq72) => have qq74 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq71 :); have qq75 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (HFinset A)) qq6 qq71 :); have qq78 := (fun (qq76 : NSA.Obj.El qq71.obj) => @HEquiv.eval._proof_1 (Sea A) (Sea A) q (qq72 qq76) :); have qq79 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2)
          (@legal_auto _ _ _ qq11 qq12 qq71) qq73 :); have qq80 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (l qq71) qq75) (fun i => HEquiv.eval q (qq72 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq78 qq79) :); have qq81 := (Plot.app (Plot.app
          (@Flag.legal_excess G κ C qq71) qq74) qq80 :); have qq82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) ∅ qq71 :); have qq83 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (l qq71) qq82) (fun i => HEquiv.eval q (qq72 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ qq78 qq79) :); (Plot.app (Plot.app qq81 qq83) (@legal_auto _ _ _ (Scale.instAllLegalR G) r qq71) :)
        have qq86 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq20 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess (X qq6 (HEquiv.eval q i))
          (X ∅ (HEquiv.eval q i)) r) qq85
        have qq87 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq29) (fun i => Flag.excess (X qq6 (HEquiv.eval q i)) (X ∅ (HEquiv.eval q i)) r) qq86
        have qq88 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq30 qq31 _ (@instSupportSupp (Sea A) qq29)
        have qq89 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq32 (Sums.add _ qq70 (Sums.mul_left _ 2 qq87)) True.intro qqq0)); intro; exact loud_bound _ _ (h.light _) r
  have t : Small (QS 0) m (ex (X {fst p}) (X ∅) r) :=
    h.surf.tail {fst p} 0 (by decide) (by
      rw [show HFinset.card ({fst p} : HFinset A) = 1 from by (suffices qqq0 : ∀ {x23 : Type}, ∀ {x24 : Ports x23}, @Eq ℕ (Finset.card {x24.a}) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have qq22 := fun (qq1 : ShelfModel.Stage) => have qq20 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 A qq2) => have qq18 := (fun (qq4 : Reidx qq1)
                                                                    (qq5 : (i : ShelfModel.Sample) → Ports (qq2 (qq4.run i))) (qq6 : Rep qq4.stage p qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq8 := (Transfer.Prog.models_push _
                                                                    (fun ρ => Ports ρ.2) (Pier A) _ p _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ qq8 :);
                                                                    have qq10 := (@Transfer.Prog.models_push qq4.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                    (GermKit.U.standard Type) Transfer.Prog.empty A) (fst p) (fun i => ⟨PUnit.unit, qq2 (qq4.run i)⟩) (fun i => (qq5 i).a) qq7 qq9 :);
                                                                    have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (fst p)) _ qq10 :); have qq12 := (@Transfer.Prog.models_push qq4.stage
                                                                    ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({fst p})
                                                                    (fun i => ⟨PUnit.unit, qq2 (qq4.run i)⟩) (fun i => {(qq5 i).a}) qq7 qq11 :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 A ({fst p})) _ qq12 :);
                                                                    have qq14 := (Transfer.tr_eq _ _ (HFinset.card {fst p}) _ _ _ qq13 (@Transfer.tr_std qq4.stage ℕ 1) :); have qq16 := (fun (qq15 : ShelfModel.Sample) => @qqq0 (qq2
                                                                    (qq4.run qq15)) (qq5 qq15) :); (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq14 qq16) :) :); (Transfer.discharge _ _ (Pier A) _ _
                                                                    (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ A _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq18 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq20 :)
                                                                  exact Transfer.doneClose _ _ qq22); rename_i qqc1 qqc0; clear A qqc1 X f p h impossible loud l q i qqc0 v a b d; intro A p); simp]
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 : (Hy ℝ) := hnatCast 1
       have qq3 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
       have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
       let qq6 := Tropic.Step.one qq5
       have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (Q 0) (Q 5) qq6) (@Iff.refl _) qq3
       have qq8 := Tropic.Step.cmp_link qq5 (Scale.v (QS 5)) (Q 5) qq6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq7)
       let qq10 := Tropic.Step.two qq5
       have qq12 := Tropic.Op.aliasEq qq5 qq2 qq6 Cash.NSARules.nat_one
       have qq13 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
       have qq14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq13 rfl
       have qq15 := Tropic.X.NF.scale qq5 qq6 qq2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps
         (Hy ℝ) (Tropic.X.NF.setup qq5))) 0 1 0 0 rfl qq12 (Tropic.X.NF.one qq5) qq14
       have qq19 := fun (qq11 : ¬Tropic.Cmp qq5 qq10 qq6 qq2) => have qq16 := (Tropic.X.D.small qq5 false qq6 false qq2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup qq5))) qq15 qq11 :); have qq17 := (Tropic.X.D.donePos _ _ _ _ qq16 (Tropic.X.NF.one qq5) :);
         (Tropic.Step.cmp_link qq5 (Scale.v (QS 5)) (Q 5) qq6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq7) qq17 :)
       have qq22 := fun (qq9 : ¬Tropic.Cmp qq5 qq10 qq2 qq6) => have qq20 := (Tropic.X.D.small _ false _ false qq6 _ (Tropic.X.NF.one qq5) qq9 :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq19) qq8 (Tropic.X.D.donePos _ _ _ _ qq20 qq15) :)
       have qq23 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq19) qq8
       have qq24 := Tropic.spot_intro qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => qq6) fun h => qq2 }) 1 qq2 5 rfl rfl
       have qq25 := Tropic.spot_intro qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => qq6) fun h => qq2 }) 0 qq6 5 rfl rfl
       have qq26 := Tropic.Mag.weak _ _ _ _ _ _ qq24 _ _ qq25 (Classical.byContradiction qq22) qq23 (Tropic.Mag.twoMark qq5 (Scale.v (QS 0)))
       have qq27 := Tropic.checked qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => qq6) fun h => qq2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
       have qq29 := fun (qq1 : ¬Scale.Mod (QS 0) qq2) => have qq28 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq25 _ _ qq24 qq1 qq8 _ qq26 qq27 :); (Tropic.Mag.finish _ _ qq28 :)
       exact Classical.byContradiction qq29))
  have n : 0 ≤ ex (X {fst p}) (X ∅) 1 := ex_nn (lx := by exact fun I => Plot.app (l I) (legal_auto {fst p} I)) (ly := by exact fun I => Plot.app (l I) (legal_auto ∅ I)) _
  unfold r at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 _
   let qq2 := Q 2
   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
   let qq6 := Tropic.Step.one qq5
   have qq7 := @Nat.le_of_ble_eq_true (Nat.succ 5) 510000000 rfl
   have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 (Q 5) (Q 510000000) qq6) (@Iff.refl _) (Q_gap qq7)
   have qq9 := Tropic.Step.cmp_link qq5 (Scale.v ledgerD) (Q 510000000) qq6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq8)
   let qq10 := Scale.res G qq2
   let qq11 := qq2 - Scale.R.val qq10
   let qq12 := Tropic.Step.cost qq5 (Scale.v ledgerD)
   have qq13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq14 := Tropic.Op.inv qq5 2
   let qq15 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq10) (@Scale.R.val G 2)
   let qq16 := Scale.v (QS 0)
   let qq17 := Tropic.Step.cost qq5 qq16
   have qq18 := @instHFiniteOfTestable _ (@traceCut._proof_2 _ qqi1)
   have qq19 := @tape_nonempty A Reed
   have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
   have qq21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let qq22 := Scale.R.val (ravg fun i => Sub.leak ((X {fst p} (HEquiv.eval q i)).cut (9 / 10)) ⊥)
   let qq23 := Tropic.Op.inv qq5 (Scale.R.val m)
   let qq24 := qq10 / 2
   let qq25 := Scale.R.val qq24 ^ 2
   let qq26 := qq24 ^ 2
   let qq27 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val qq26)
   have qq28 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
   have qq29 := @instHFiniteProdObj _ _ qq28 (instHFiniteHFin extent)
   have qq30 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qqi1)
   have qq31 := @instHFiniteOfTestable _ (@instTestableOfAir _ qq30)
   have qq32 := @instHFiniteArr _ _ qq31 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have qq33 := @instHFiniteArr _ _ qq29 qq32
   let qq34 := ravg fun x => Sub.leak ((X {fst p} (HEquiv.eval q x)).cut (9 / 10)) ⊥
   let qq35 := ravg fun x => Sub.leak ⊤ ((X {fst p} (HEquiv.eval q x)).cut (-(9 / 10)))
   let qq36 := Scale.R.val qq34 + Scale.R.val qq35
   let qq37 := Scale.R.val (2 * qq26) * Scale.R.val (qq34 + qq35)
   let qq38 := Scale.R.val (ex (X {fst p}) (X ∅) 1)
   have qq39 := @Loud._proof_1 _ qqi1
   let qq40 := ex (X {fst p}) (X ∅) 1
   let qq41 := Scale.R.val qq40 / Scale.R.val m
   let qq42 := Q 0
   let qq43 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq38
   let qq44 := Tropic.Step.zero qq5
   let qq45 := Scale.R.val (ravg fun i => Sub.leak ⊤ ((X {fst p} (HEquiv.eval q i)).cut (-(9 / 10))))
   let qq46 := Scale.R.val (ex (X {fst p}) (X ∅) qq24)
   let qq47 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) qq46
   let qq48 : (Tropic.Basis qq5) := { base := 37, env := Tropic.fork qq5 18 (Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq6) (Tropic.fork qq5 2 (fun h => qq2) fun h => qq12))
                                        (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => Scale.v ledgerD) fun h => Tropic.Step.cost qq5 (Q 510000000)) (Tropic.fork qq5 6 (fun h => Q 510000000) (Tropic.fork qq5 7 (fun h =>
                                        Tropic.Step.cost qq5 qq2) fun h => Q 5)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => Tropic.Step.cost qq5 (Q 5)) fun h => 2) (Tropic.fork qq5 11 (fun h => qq14)
                                        (Tropic.fork qq5 12 (fun h => Tropic.Op.sub qq5 2 (Scale.v ledgerD)) fun h => qq15))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => Scale.R.val qq10) fun h => qq17) (Tropic.fork qq5 16 (fun h =>
                                        qq16) (Tropic.fork qq5 17 (fun h => qq22 / Scale.R.val m) fun h => qq22))))) (Tropic.fork qq5 27 (Tropic.fork qq5 22 (Tropic.fork qq5 20 (Tropic.fork qq5 19 (fun h => qq23) fun h => qq25)
     (Tropic.fork qq5 21 (fun h => qq27) fun h => qq36)) (Tropic.fork qq5 24 (Tropic.fork qq5 23 (fun h => qq37) fun h => qq38) (Tropic.fork qq5 25 (fun h => qq41) (Tropic.fork qq5 26 (fun h => qq42) fun h => Tropic.Op.sub qq5 2 qq16))))
     (Tropic.fork qq5 32 (Tropic.fork qq5 29 (Tropic.fork qq5 28 (fun h => Scale.R.val m) fun h => qq43) (Tropic.fork qq5 30 (fun h => qq44) (Tropic.fork qq5 31 (fun h => qq45) fun h => qq45 / Scale.R.val m))) (Tropic.fork qq5 34
     (Tropic.fork qq5 33 (fun h => qq47) fun h => Scale.R.val (2 * qq26 * (qq34 + qq35)) + Scale.R.val (2 * ex (X {fst p}) (X ∅) qq24)) (Tropic.fork qq5 35 (fun h => Tropic.Op.sub qq5 qq38 (Scale.R.val
     (2 * qq26 * (qq34 + qq35)) + Scale.R.val (2 * ex (X {fst p}) (X ∅) qq24))) (Tropic.fork qq5 36 (fun h => qq46) fun h => qq46 / Scale.R.val m))))) }
   have qq49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl)
   have qq50 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Q 5) (Scale.v G)) qq2) _ (Tropic.Mag.negUnit _ _ _ qq49)
   have qq51 := Tropic.spot_intro qq5 qq48 6 (Q 510000000) 37 rfl rfl
   let qq53 := Tropic.Step.two qq5
   have qq54 := Tropic.Mag.ofUnit _ _ (Q 5) _ (Tropic.Mag.negUnit _ _ _ qq49)
   have qq59 := Tropic.Mag.ofUnit _ _ (Q 5) _ qq49
   have qq61 := fun (qq52 : Tropic.Cmp qq5 qq53 (Tropic.Step.cost qq5 (Q 510000000)) qq6) => have qq55 := (Tropic.Mag.plus _ _ _ _ qq54 _ (@Tropic.Mag.weak qq5 qq48 _ qq53 _ _ (@Tropic.spot_intro qq5 qq48 5 _ 37 rfl rfl) qq6 _
     (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq52 (@Tropic.Step.cmp_link qq5 qq53 _ _ (@Tropic.Step.cost_lb qq5 _) (Tropic.Step.cmp_z _ _ _ _ qq8)) (@Tropic.Mag.twoMark qq5 _)) :); have qq56 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq5 qq48 5 _ 37 rfl rfl) _ qq55 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); have qq57 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq48 5 _ 37 rfl rfl) qq56 :);
     have qq58 := (Tropic.Mag.plus _ _ _ _ qq57 _ (@Tropic.Mag.weak qq5 qq48 _ qq53 _ _ qq51 _ _ (@Tropic.spot_intro qq5 qq48 5 _ 37 rfl rfl) (@Tropic.Step.cost_lb qq5 _) (Tropic.Step.cmp_z _ _ _ _ qq8) (@Tropic.Mag.twoMark qq5 _)) :);
     have qq60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ qq51 qq8 qq9 _ (Tropic.Mag.plus _ _ _ _ qq59 _ qq58) (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq60 :)
   have qq62 := Tropic.spot_intro qq5 qq48 5 (Tropic.Step.cost qq5 (Q 510000000)) 37 rfl rfl
   have qq63 := Tropic.Step.cmp_link _ qq53 _ _ (Tropic.Step.cost_lb qq5 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ qq8)
   have qq64 := Tropic.Mag.twoMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Q 5) (Scale.v G)) qq2)
   have qq65 := Tropic.Mag.weak _ _ _ qq53 _ _ qq62 _ _ qq51 (Tropic.Step.cost_ub _ _ qq61) qq63 qq64
   have qq66 := Tropic.spot_intro qq5 qq48 4 (Scale.v ledgerD) 37 rfl rfl
   have qq67 := @Surf.coarse _ _ _ _ _ qqi1 _ _ _ _ (@surf _ _ _ _ _ qqi1 _ _ _ _ h)
   have qq69 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq5 qq48 10 2 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.Op.castRow qq5 2)
   have qq70 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq5 qq48 _ (@Tropic.Lin.rscale qq5 qq48 qq14 _ (Tropic.spot_intro qq5 qq48 11 qq14 37 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) 2 1
     (@Tropic.Op.scaleInv qq5 _ 0 1 (Tropic.Op.castRow qq5 2)))) 2
   have qq71 := Tropic.spot_intro qq5 qq48 12 (Tropic.Op.sub qq5 2 (Scale.v ledgerD)) 37 rfl rfl
   have qq72 := Tropic.Lin.radd _ _ _ _ qq71 _ _ qq66 _ _ (Tropic.spot_intro qq5 qq48 10 2 37 rfl rfl) (Tropic.Op.subRow qq5 2 (Scale.v ledgerD))
   have qq73 := Tropic.Lin.rzPlus _ _ _ qq69 _ (Tropic.Lin.rzPlus _ _ _ qq70 _ qq72)
   have qq74 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 2 (Scale.v ledgerD))) (Tropic.Op.leSub qq5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
   have qq77 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq5 2)
   have qq79 := fun (qq68 : ¬Tropic.Promo qq5 true qq14 (Scale.v ledgerD)) => have qq75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq66 qq68) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq71 qq74) :); have qq76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq73) _ qq75 :);
     (Tropic.Lin.finish qq5 qq48 true qq14 true (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro qq5 qq48 11 qq14 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 37 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) qq76 3 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq77) :)
   have qq80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq79)
   have qq83 := fun (qq81 : Tropic.Good qq5 false false qq14) => Tropic.Op.scalePos _ _ _ _ qq77 (Tropic.Step.of_zero _ _ true qq81)
   have qq84 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Q 5) (Scale.v G)) qq2)
   have qq85 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq84)
   have qq86 := Tropic.Mag.weak _ _ _ _ _ _ qq66 _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq67 (Tropic.Step.cmp_link _ qq53 _ _ qq80 qq83) qq85
   have qq90 := fun (qq88 : Tropic.Good qq5 false false qq12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq88)
   have qq98 := fun (qq87 : Tropic.Cmp qq5 qq53 qq12 qq6) => have qq91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 3 qq12 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq87 qq90 (Tropic.Mag.twoMark qq5
     (Q 5)) :); have qq92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq48 3 qq12 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq91) (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :);
     have qq93 := (Tropic.Mag.weak _ _ _ _ _ _ qq51 _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq8) qq92 :); have qq94 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak qq5 qq48 _ qq53 _ _ qq62 _ _ qq51 (Tropic.Step.cost_ub _ _ qq61) qq63 (@Tropic.Mag.twoMark qq5 _)) _ qq93 :); have qq95 := (Tropic.Mag.forceMark _ _ _ _ _ qq62 _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq94)
     (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); have qq96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq62 qq95) _ (@Tropic.Mag.weak qq5 qq48 _ qq53 _ _ qq51 _ _ qq62 (Tropic.Step.cost_lb qq5 (Q 510000000))
     (Tropic.Step.cmp_z _ _ _ _ qq8) (Tropic.Mag.twoMark qq5 (Q 5))) :); have qq97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ qq51 qq8 qq9 _ (Tropic.Mag.plus _ _ _ _ qq59 _ qq96)
     (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq97 :)
   have qq99 := Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 3 qq12 37 rfl rfl) _ _ qq66 (Tropic.Step.cost_ub _ _ qq98) qq90 qq64
   have qq100 := Tropic.Mag.plus _ _ _ _ qq50 _ (Tropic.Mag.plus _ _ _ _ qq86 _ qq99)
   have qq101 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq48 3 qq12 37 rfl rfl) _ qq100 (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
   have qq102 := Tropic.Mag.weak _ _ _ _ _ _ qq51 _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq8) qq101
   have qq103 := Tropic.Mag.plus _ _ _ _ qq50 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq102)
   have qq104 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 37 rfl rfl) _ qq103 (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
   have qq105 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq62 qq104) _ (@Tropic.Mag.weak qq5 qq48 _ qq53 _ _ qq51 _ _ qq62 (Tropic.Step.cost_lb qq5 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ qq8) qq64)
   have qq106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ (@Tropic.spot_intro qq5 _ 1 qq6 37 rfl rfl))) _ qq105
   have qq107 := Tropic.checked qq5 qq48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))))) 37 rfl rfl
   have qq108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ qq51 qq8 qq9 _ qq106 qq107
   have qq109 := Tropic.spot_intro qq5 qq48 7 (Tropic.Step.cost qq5 qq2) 37 rfl rfl
   have qq110 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 2 rfl)
   have qq111 := @Iff.mp _ (¬Tropic.Cmp qq5 qq42 qq2 qq6) (@Iff.refl _) qq110
   have qq112 := Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) _ _ qq109 (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq111) qq64
   have qq113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 qq48 _ qq2 _ (@Tropic.spot_intro qq5 qq48 7 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq5 _ _ qq2 qq84)) _ qq112
   have qq114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq48 _ _ qq49) _ qq113
   have qq116 := Tropic.spot_intro qq5 qq48 9 (Tropic.Step.cost qq5 (Q 5)) 37 rfl rfl
   have qq117 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 2) 5 rfl)
   have qq118 := @Iff.mp _ (¬Tropic.Cmp qq5 qq2 (Q 5) qq6) (@Iff.refl _) qq117
   have qq119 := Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 8 (Q 5) 37 rfl rfl) _ _ qq116 (Tropic.Step.cost_lb qq5 (Q 5)) (Tropic.Step.cmp_z _ _ _ _ qq118) qq64
   have qq120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 qq48 _ _ _ (@Tropic.spot_intro qq5 qq48 9 _ 37 rfl rfl) (@Tropic.Mag.leftMark qq5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq84))) _ qq119
   have qq121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq48 _ _ qq49) _ qq120
   have qq122 := Tropic.checked qq5 qq48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))))) 37 rfl rfl
   have qq123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 8 (Q 5) 37 rfl rfl) qq118 qq9 _ qq121 qq122
   have qq125 := fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v G) qq2 qq6) => have qq115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq3 qq9 _ qq114
     (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); have qq124 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq108 qq115) qq123 :); (Tropic.Mag.finish _ _ qq124 :)
   have qq126 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq125)
   have qq127 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq6 qq11) (@Iff.refl _) qq126
   have qq129 := Tropic.spot_intro qq5 qq48 14 (Scale.R.val qq10) 37 rfl rfl
   have qq130 := Tropic.Op.flipMul qq5 (Scale.R.val qq10) qq14 qq15 (Tropic.Op.divRow qq5 (Scale.R.val qq10) 2)
   have qq131 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) _ _ qq129 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq130 qq77)
   have qq132 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) _ _ qq129 _ _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) (Tropic.Op.subRow qq5 qq2 (Scale.R.val qq10))
   have qq133 := Tropic.Lin.ofZero _ _ true qq2 _ (Tropic.Lin.rzPlus _ _ _ qq131 _ qq132)
   have qq144 := Tropic.Lin.ofZero _ _ true qq38 _ (@Tropic.Lin.rzPlus qq5 qq48 _ (@Tropic.Lin.radd qq5 qq48 qq37 _ (@Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) qq47 _ (@Tropic.spot_intro qq5 qq48 33 qq47 37 rfl rfl) _ _
     (@Tropic.spot_intro qq5 qq48 34 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd qq5 qq48 _ _ (@Tropic.spot_intro qq5 qq48 35 _ 37 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq48 34 _ 37 rfl rfl) qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl)
     (@Tropic.Op.subRow qq5 qq38 _)))
   have qq149 := Tropic.Lin.ofZero _ _ true qq47 _ (@Tropic.Lin.rzNeg qq5 qq48 _ (@Tropic.Lin.rscale qq5 qq48 qq47 _ (Tropic.spot_intro qq5 qq48 33 qq47 37 rfl rfl) qq46 _ (@Tropic.spot_intro qq5 qq48 36 qq46 37 rfl rfl) 1 2
     (@Tropic.Op.scaleMul qq5 _ qq46 qq47 1 2 rfl (Tropic.Op.castRow qq5 2))))
   have qq158 := fun (qq156 : ¬Tropic.Cmp qq5 qq16 qq6 qq41) => @Iff.mp _ (¬¬Grow qq16 1 (Scale.R.val (qq40 / m))) (@Iff.refl _) (loud (fst p)) (@Iff.mpr _ _ (@Iff.refl _) qq156)
   have qq161 := fun (qq155 : Tropic.Good qq5 false false qq38) => have qq159 := (Tropic.Step.prod_left qq5 qq38 qq23 qq41 (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) qq155 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq158) qq9 qq159 :)
   have qq166 := fun (qq163 : Tropic.Good qq5 false false qq23) => have qq164 := (Tropic.Step.prod_right _ qq38 _ qq41 (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) qq163 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq158) qq9 qq164 :)
   have qq170 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 25 qq41 37 rfl rfl) (Classical.byContradiction qq158) qq9 (Tropic.Mag.rootMark qq5 qq16)
   have qq173 := fun (qq147 : Tropic.Promo qq5 true qq38 qq47) => have qq153 := (fun (qq148 : ¬Tropic.Promo qq5 true qq47 qq46) => have qq150 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 36 qq46 37 rfl rfl) qq148 :);
     have qq151 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36))) qq150 2 :); (Tropic.Lin.finish qq5 qq48 true qq47 true (Tropic.Pack.spot (Nat.pow 37 33)) (Tropic.spot_intro qq5 qq48 33 qq47 37 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 36)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 36))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq149 _ qq151) 0 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ qq147) :) :); have qq154 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq153) :); have qq162 := (Tropic.Step.cmp_link _ qq53 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq147) qq161 :); have qq167 := (Tropic.Step.prod_nz qq5 qq46 qq23 (qq46 / Scale.R.val m) (Tropic.Op.divRow qq5 qq46
     (Scale.R.val m)) (Tropic.Step.cmp_link _ qq53 _ _ qq154 qq162) qq166 :); have qq168 := (Tropic.Mag.ofUnit _ _ qq16 _ (@Tropic.Mag.negUnit qq5 qq48 _ (@Tropic.Mag.ofMul qq5 qq48 qq46 _
     (Tropic.spot_intro qq5 qq48 36 qq46 37 rfl rfl) qq23 _ (@Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq48 37 _ 37 rfl rfl) (Tropic.Op.divRow qq5 qq46 (Scale.R.val m)) qq167)) :);
     have qq169 := (Tropic.Mag.plus _ _ _ _ qq168 _ (@Tropic.Mag.ofUnit qq5 qq48 qq16 _ (@Tropic.Mag.ofMul qq5 qq48 qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq23 _ (@Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) qq41 _
     (@Tropic.spot_intro qq5 qq48 25 qq41 37 rfl rfl) (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) (@Tropic.Step.cmp_link qq5 qq16 qq6 qq41 (Classical.byContradiction qq158) qq9))) :); have qq171 := (Tropic.Mag.plus _ _ _ _ qq170 _
     (@Tropic.Mag.plus qq5 qq48 qq16 _ (@Tropic.Mag.weak qq5 qq48 qq16 qq53 qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq47 _ (Tropic.spot_intro qq5 qq48 33 qq47 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq147) qq161
     (@Tropic.Mag.twoMark qq5 qq16)) _ (@Tropic.Mag.weak qq5 qq48 qq16 qq53 qq47 _ (Tropic.spot_intro qq5 qq48 33 qq47 37 rfl rfl) qq46 _ (Tropic.spot_intro qq5 qq48 36 qq46 37 rfl rfl) qq154 qq162 (@Tropic.Mag.twoMark qq5 qq16))) :);
     have qq172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 qq48 37 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) qq167 _ (Tropic.Mag.plus _ _ _ _ qq169 _ qq171)
     (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq172 :)
   have qq174 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 33 qq47 37 rfl rfl) qq173
   have qq175 := Tropic.spot_intro qq5 qq48 35 (Tropic.Op.sub qq5 qq38 (Scale.R.val (2 * qq26 * (qq34 + qq35)) + Scale.R.val (2 * ex (X {fst p}) (X ∅) qq24))) 37 rfl rfl
   have qq176 := @Iff.mp (qq38 ≤ Scale.R.val (2 * qq26 * (qq34 + qq35) + 2 * ex (X {fst p}) (X ∅) qq24)) (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq38 (Scale.R.val (2 * qq26 * (qq34 + qq35)) + Scale.R.val (2 * ex (X {fst p})
     (X ∅) qq24)))) (@Tropic.Op.leSub qq5 qq38 _) (@Iff.mp _ _ (@RTrop.le G _ _) d)
   have qq177 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 33))) qq174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 35))) (Tropic.Lin.ofGood _ _ _ qq38 _ _ _ qq175 qq176)
   have qq180 := @Surf.pos _ _ _ _ _ qqi1 _ _ _ _ (@surf _ _ _ _ _ qqi1 _ _ _ _ h)
   have qq182 := fun (qq179 : ¬Tropic.Good qq5 true false qq23) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good qq5 true true (Scale.R.val m)) (Tropic.Op.ltNot qq5 qq44 (Scale.R.val m)) (Iff.mp
     (@RTrop.lt G 0 m) qq180) (@Iff.mp _ _ (@Tropic.Step.inv_good qq5 _ qq23 rfl _ _) (@Tropic.Step.sign_cover qq5 qq23 qq179))
   have qq183 := Tropic.Step.prod_sign qq5 qq38 qq23 qq41 (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) false false (@Iff.mp _ _ (@RTrop.le G _ _) n) (Classical.byContradiction qq182)
   have qq186 := fun (qq178 : Tropic.Good qq5 true true qq38) => have qq184 := (Tropic.Step.prod_sign qq5 qq38 qq23 qq41 (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) true false qq178 (Classical.byContradiction qq182) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq158) qq9 (Tropic.Step.sign_zero _ _ qq183 qq184) :)
   have qq188 := fun (qq143 : ¬Tropic.Promo qq5 true qq38 qq37) => have qq145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) qq143 :); have qq146 := (Tropic.Lin.plus _ _ _ _ _ qq144 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 23))) qq145 :); (Tropic.Lin.finish qq5 qq48 true qq38 true (Tropic.Pack.spot (Nat.pow 37 24)) (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 34)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 35)) (Tropic.Pack.spot (Nat.pow 37 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 37 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 35)))))
                                                      (Tropic.Lin.plus _ _ _ _ _ qq146 _ qq177) 0 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq186 :)
   have qq189 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq188)
   have qq192 := fun (qq142 : Tropic.Good qq5 false false qq36) => have qq190 := (Tropic.Step.prod_right qq5 qq27 qq36 qq37 rfl qq142 :); (Tropic.Step.cmp_link _ qq53 _ _ qq189 qq161 qq190 :)
   let qq195 := Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Scale.v pebble) qq42) qq2
   have qq199 := Tropic.Lin.ofZero _ _ false qq27 _ (@Tropic.Lin.rzNeg qq5 qq48 _ (@Tropic.Lin.rscale qq5 qq48 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq25 _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) 1 2
     (@Tropic.Op.scaleMul qq5 _ qq25 qq27 1 2 rfl (Tropic.Op.castRow qq5 2))))
   have qq205 := fun (qq202 : Tropic.Good qq5 false false qq27) => have qq203 := (Tropic.Step.prod_left qq5 qq27 qq36 qq37 rfl qq202 :); (Tropic.Step.cmp_link _ qq53 _ _ qq189 qq161 qq203 :)
   have qq207 := fun (qq198 : ¬Tropic.Cmp qq5 qq53 qq27 qq25) => have qq200 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) qq198 :); have qq201 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 20))) qq200 2 :); (Tropic.Lin.finish qq5 qq48 false qq27 true (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 20)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 37 20))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq199 _ qq201) 0 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq205 :)
   have qq209 := fun (qq197 : Tropic.Good qq5 false false qq15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq207) qq205 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq5 qq15 qq25 1 rfl) qq197)
   have qq210 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) _ rfl qq209
   have qq212 := Tropic.Mag.ofUnit _ _ qq195 _ (Tropic.Mag.negUnit _ _ _ qq49)
   have qq216 := fun (qq214 : Tropic.Good qq5 false false qq42) => @Iff.mp (0 < qq42) (¬Tropic.Good qq5 true true qq42) (Tropic.Op.ltNot qq5 qq44 qq42) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq5 qq42 true qq214)
   have qq217 := Tropic.Mag.ofUnit _ _ qq53 _ (Tropic.Mag.negUnit _ _ _ qq49)
   have qq220 := fun (qq218 : Tropic.Good qq5 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq218)
   have qq224 := @Iff.mp _ (¬Tropic.Cmp qq5 qq53 qq42 qq6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have qq225 := Tropic.checked qq5 qq48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 26))))) 37 rfl rfl
   have qq227 := fun (qq213 : Tropic.Cmp qq5 qq53 qq17 qq6) => have qq221 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 15 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq213 qq220
     (Tropic.Mag.rootMark qq5 qq53) :); have qq222 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq48 15 qq17 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq217 _ qq221) (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :);
     have qq223 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 26 qq42 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@And.right _ _ (@QS_cmp _)) qq216 qq222 :); have qq226 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 26 qq42 37 rfl rfl) qq224 qq9 _ qq223 qq225 :); (Tropic.Mag.finish _ _ qq226 :)
   have qq228 := Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 15 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 16 qq16 37 rfl rfl) (Tropic.Step.cost_ub _ _ qq227) qq220 (Tropic.Mag.twoMark qq5 qq195)
   have qq230 := Tropic.Lin.rzPlus _ _ _ qq69 _ (@Tropic.Lin.rzPlus qq5 qq48 _ qq70 _ (@Tropic.Lin.radd qq5 qq48 _ _ (@Tropic.spot_intro qq5 qq48 27 _ 37 rfl rfl) qq16 _ (Tropic.spot_intro qq5 qq48 16 qq16 37 rfl rfl) _ _
     (Tropic.spot_intro qq5 qq48 10 2 37 rfl rfl) (@Tropic.Op.subRow qq5 _ qq16)))
   have qq232 := Tropic.spot_intro qq5 qq48 27 (Tropic.Op.sub qq5 2 qq16) 37 rfl rfl
   have qq233 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 2 qq16)) (Tropic.Op.leSub qq5 2 qq16) (Scale.two_le (QS 0))
   have qq237 := fun (qq229 : ¬Tropic.Promo qq5 true qq14 qq16) => have qq231 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 16 qq16 37 rfl rfl) qq229 :); have qq234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 16))) qq231 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27))) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq232 qq233) :); have qq235 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq14 _ qq230) _ qq234 :); (Tropic.Lin.finish qq5 qq48 true qq14 true (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro qq5 qq48 11 qq14 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 1)))) 2)
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 27)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27))))) qq235 3 (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
                                                              (Tropic.Op.scalePos _ _ _ _ qq77) :)
   have qq238 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq237)
   have qq239 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq5 qq195 _ qq2 (@Tropic.Mag.rootMark qq5 qq195))
   have qq240 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 16 qq16 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq53 _ _ qq238 qq83) qq239
   have qq241 := Tropic.Mag.plus _ _ _ _ qq212 _ (Tropic.Mag.plus _ _ _ _ qq228 _ qq240)
   have qq242 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq48 15 qq17 37 rfl rfl) _ qq241 (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
   have qq243 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 25 qq41 37 rfl rfl) (Classical.byContradiction qq158) qq9 qq242
   have qq244 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq48 qq195 _ (@Tropic.Mag.ofMul qq5 qq48 qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq23 _ (@Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) qq41 _
     (Tropic.spot_intro qq5 qq48 25 qq41 37 rfl rfl) (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) (@Tropic.Step.cmp_link qq5 qq16 qq6 qq41 (Classical.byContradiction qq158) qq9))) _ qq243
   have qq245 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq48 qq195 _ (@Tropic.Mag.ofMul qq5 qq48 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq36 _ (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) qq37 _
     (Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) rfl (@Tropic.Step.cmp_link qq5 qq53 qq38 qq37 qq189 qq161))) _ qq244
   have qq246 := Tropic.Mag.marked _ _ _ _ _ qq109 (@Tropic.Mag.rightMark qq5 qq195 _ qq2 (@Tropic.Mag.rootMark qq5 qq195))
   have qq247 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq246 2) _ (@Tropic.Mag.plus qq5 qq48 qq195 _ (@Tropic.Mag.times qq5 qq48 qq195 _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq2 _
     (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) _ _ qq109 (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq111) (Tropic.Mag.twoMark qq5 qq195)) 2) _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq38 _
     (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq37 _ (Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) qq189 qq161 (Tropic.Mag.twoMark qq5 qq195)))
   have qq252 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq111 qq9 _ (@Tropic.Mag.plus qq5 qq48 qq195 _ (@Tropic.Mag.ofUnit qq5 qq48 qq195 _ qq49) _
     (@Tropic.Mag.plus qq5 qq48 qq195 _ qq246 _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq2 _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) _ _ qq109 (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq111)
     (Tropic.Mag.twoMark qq5 qq195)))) (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
   have qq253 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq5 qq195 _ qq2 (@Tropic.Mag.rootMark qq5 qq195))
   have qq254 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 8 (Q 5) 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq118) qq253
   have qq255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 8 (Q 5) 37 rfl rfl) qq118 qq9 _ qq254 (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
   have qq265 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq49)
   have qq266 := Tropic.spot_intro qq5 qq48 28 (Scale.R.val m) 37 rfl rfl
   have qq268 := Tropic.Step.inv_good qq5 (Scale.R.val m) qq23 rfl false false
   have qq271 := fun (qq267 : Tropic.Good qq5 false false (Scale.R.val m)) => have qq269 := (Tropic.Step.prod_right _ qq38 _ qq41 (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) (Iff.mpr qq268 qq267) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq158) qq9 qq269 :)
   have qq272 := Tropic.Mag.ofInv _ _ _ _ qq266 _ _ (Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) rfl qq271
   have qq274 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq272
   have qq277 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq210
   have qq282 := fun (qq279 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) qq38) => have qq280 := (Tropic.Step.prod_left qq5 qq38 qq23 qq41 (Tropic.Op.divRow qq5 qq38 (Scale.R.val m)) (@Iff.mp _ _ (@Tropic.Op.eqZero qq5 qq38) qq279) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq158) qq9 qq280 :)
   have qq283 := Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (Iff.mpr (@Iff.refl _) qq282)
   have qq285 := fun (qq278 : ¬Tropic.Cmp qq5 (Scale.v G) qq6 qq43) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq43) (@Iff.refl _) qq283 (@Iff.mpr _ _ (@Iff.refl _) qq278)
   have qq286 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 29 qq43 37 rfl rfl) (Classical.byContradiction qq285) qq9 (Tropic.Mag.rootMark qq5 (Scale.v G))
   have qq287 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq48 _ _ (@Tropic.Mag.ofMul qq5 qq48 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq36 _ (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) qq37 _
     (Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) rfl (@Tropic.Step.cmp_link qq5 qq53 qq38 qq37 qq189 qq161))) _ qq286
   have qq289 := Tropic.Mag.weak _ _ _ _ _ _ qq266 _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@Scale.R.mod G m) qq271 (Tropic.Mag.rootMark qq5 (Scale.v G))
   have qq293 := Tropic.Lin.ofZero _ _ false qq43 _ (@Tropic.Lin.rzNeg qq5 qq48 _ (@Tropic.Lin.radd qq5 qq48 qq43 _ (Tropic.spot_intro qq5 qq48 29 qq43 37 rfl rfl) qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq44 _
     (@Tropic.spot_intro qq5 qq48 30 qq44 37 rfl rfl) (@Tropic.Op.subRow qq5 qq44 qq38)))
   have qq294 := Tropic.Lin.ofGood _ _ false qq43 true _ _ (Tropic.spot_intro qq5 qq48 30 qq44 37 rfl rfl) rfl
   have qq297 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq285) qq9
   have qq299 := fun (qq292 : ¬Tropic.Cmp qq5 qq53 qq43 qq38) => have qq295 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq292 :); have qq296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 30))) qq294 (Tropic.Pack.spot (Nat.pow 37 24)) qq295 :); (Tropic.Lin.finish qq5 qq48 false qq43 true (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.spot_intro qq5 qq48 29 qq43 37 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 37 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 30))) (Tropic.Pack.spot
                                                                                               (Nat.pow 37 24)))) (Tropic.Lin.plus _ _ _ _ _ qq293 _ qq296) 0 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq297 :)
   have qq300 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 29 qq43 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) (Classical.byContradiction qq299) qq297 (Tropic.Mag.twoMark qq5 (Scale.v G))
   have qq317 := fun (qq314 : Tropic.Good qq5 true true qq25) => have qq315 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even qq5 qq15 qq25 1 rfl) qq314 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq207) qq205 qq315 :)
   have qq319 := fun (qq311 : ¬Tropic.Promo qq5 true qq25 qq27) => have qq312 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq311 :); have qq313 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq5 qq48 _ qq25 _ (@Tropic.Lin.rscale qq5 qq48 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq25 _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) 1 2 (@Tropic.Op.scaleMul qq5 _ qq25 qq27 1 2 rfl
     (Tropic.Op.castRow qq5 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))) qq312 :);
     (Tropic.Lin.finish qq5 qq48 true qq25 true (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 21)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 20)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21)))) qq313 1 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq317 :)
   have qq321 := fun (qq310 : ¬Tropic.Good qq5 true false qq27) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq319) (Tropic.Step.sign_cover _ _ qq310)
   have qq324 := fun (qq309 : Tropic.Good qq5 true true qq36) => have qq322 := (Tropic.Step.prod_sign qq5 qq27 qq36 qq37 rfl false true (Classical.byContradiction qq321) qq309 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq188) qq322 :)
   have qq351 := fun (qq135 : ¬Tropic.Good qq5 true true qq15) => have qq304 := (fun (qq139 : Tropic.Promo qq5 true qq36 qq22) => have qq193 := (Tropic.Step.cmp_link _ qq53 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq139) qq192 :);
     have qq194 := (Tropic.Step.prod_nz _ qq22 _ (qq22 / Scale.R.val m) (Tropic.Op.divRow qq5 qq22 (Scale.R.val m)) qq193 qq166 :); have qq196 := (Tropic.Mag.ofUnit _ _ qq195 _ (@Tropic.Mag.negUnit qq5 qq48 _
     (@Tropic.Mag.ofMul qq5 qq48 qq22 _ (Tropic.spot_intro qq5 qq48 18 qq22 37 rfl rfl) qq23 _ (@Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq48 17 _ 37 rfl rfl) (Tropic.Op.divRow qq5 qq22
     (Scale.R.val m)) qq194)) :); have qq211 := (Tropic.Mag.plus _ _ _ _ qq196 _ (Tropic.Mag.ofUnit _ _ qq195 _ qq210) :); have qq248 := (Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) _ _
     (Tropic.spot_intro qq5 qq48 18 qq22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq139) qq192 (Tropic.Mag.twoMark qq5 qq195) :); have qq257 := (fun (qq141 : Tropic.Cmp qq5 qq53 qq15 qq2) => have qq249 := (Tropic.Mag.plus _ _ _ _ qq248 _
     (@Tropic.Mag.plus qq5 qq48 qq195 _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq25 _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) (Classical.byContradiction qq207) qq205
     (Tropic.Mag.twoMark qq5 qq195)) _ (@Tropic.Mag.times qq5 qq48 qq195 _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq15 _ (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq141 qq209
     (Tropic.Mag.twoMark qq5 qq195)) 2)) :); have qq250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq211 _ qq245) _ (Tropic.Mag.plus _ _ _ _ qq247 _ qq249) :); have qq251 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq5 qq48 17 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) qq194 _ qq250 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); have qq256 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq251 qq252) qq255 :); (Tropic.Mag.finish _ _ qq256 :) :); have qq258 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq257 :); have qq263 := (fun
     (qq140 : ¬Tropic.Promo qq5 false qq15 qq11) => have qq259 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq140 :); have qq260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2))) qq258 (Tropic.Pack.spot (Nat.pow 37 0)) qq259 :); have qq261 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq48 _ qq15 _ (@Tropic.Lin.rzPlus qq5 qq48 _ (@Tropic.Lin.rzNeg qq5 qq48 _ qq131) _
     (@Tropic.Lin.rzNeg qq5 qq48 _ qq132))) _ qq260 :); (Tropic.Lin.finish qq5 qq48 true qq15 true (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 14)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.spot (Nat.pow 37 0)))) qq261 1
     (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq135 :) :); have qq264 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq263) :); have qq273 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit qq5 qq48 _
     (@Tropic.Mag.ofMul qq5 qq48 qq22 _ (Tropic.spot_intro qq5 qq48 18 qq22 37 rfl rfl) qq23 _ (Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq48 17 _ 37 rfl rfl) (Tropic.Op.divRow qq5 qq22
     (Scale.R.val m)) qq194)) :); have qq275 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq265 3) _ (Tropic.Mag.plus _ _ _ _ qq274 _ qq273) :); have qq276 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (@Tropic.spot_intro qq5 qq48 17 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) qq194 :); have qq288 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq276 _ qq277) _ qq287 :);
     have qq290 := (Tropic.Mag.plus _ _ _ _ qq289 _ (@Tropic.Mag.plus qq5 qq48 _ _ (@Tropic.Mag.strong qq5 qq48 _ _ qq11 _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq127
     (Tropic.Step.cmp_link _ qq53 _ _ qq264 qq209)) _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq37 _ (Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) qq189 qq161
     (@Tropic.Mag.twoMark qq5 _))) :); have qq291 := (Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 18 qq22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq139) qq192
     (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq301 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq291 _ qq300) _ (@Tropic.Mag.plus qq5 qq48 _ _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq27 _
     (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq25 _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) (Classical.byContradiction qq207) qq205 (Tropic.Mag.twoMark qq5 (Scale.v G))) _ (@Tropic.Mag.times qq5 qq48 _ _
     (@Tropic.Mag.weak qq5 qq48 _ qq53 qq15 _ (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq264 qq209 (Tropic.Mag.twoMark qq5 (Scale.v G))) 2)) :);
     have qq302 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq275 _ qq288) _ (Tropic.Mag.plus _ _ _ _ qq290 _ qq301) :); have qq303 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) _ _
     (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq127 (Tropic.Step.cmp_link _ qq53 _ _ qq264 qq209) _ qq302 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq303 :) :); have qq305 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq48 18 qq22 37 rfl rfl) qq304 :); have qq326 := (fun (qq138 : ¬Tropic.Promo qq5 true qq36 qq45) => have qq306 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 31 qq45 37 rfl rfl) qq138 :);
     have qq307 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) qq305 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) qq306 :); have qq308 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq5 qq48 _ qq36 _ (@Tropic.Lin.radd qq5 qq48 qq22 _ (@Tropic.spot_intro qq5 qq48 18 qq22 37 rfl rfl) qq45 _ (@Tropic.spot_intro qq5 qq48 31 qq45 37 rfl rfl) qq36 _
     (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) rfl)) _ qq307 :); (Tropic.Lin.finish qq5 qq48 true qq36 true (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 31))))) qq308 0 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq324 :) :); have qq327 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq326) :); have qq328 := (Tropic.Step.prod_nz qq5 qq45 qq23
     (qq45 / Scale.R.val m) (Tropic.Op.divRow qq5 qq45 (Scale.R.val m)) (Tropic.Step.cmp_link _ qq53 _ _ qq327 qq192) qq166 :); have qq329 := (Tropic.Mag.ofUnit _ _ qq195 _ (@Tropic.Mag.negUnit qq5 qq48 _ (@Tropic.Mag.ofMul qq5 qq48 qq45 _
     (Tropic.spot_intro qq5 qq48 31 qq45 37 rfl rfl) qq23 _ (Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq48 32 _ 37 rfl rfl) (Tropic.Op.divRow qq5 qq45 (Scale.R.val m)) qq328)) :);
     have qq330 := (Tropic.Mag.plus _ _ _ _ qq329 _ (Tropic.Mag.ofUnit _ _ qq195 _ qq210) :); have qq331 := (Tropic.Mag.weak _ _ _ qq53 _ _ (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) _ _
     (Tropic.spot_intro qq5 qq48 31 qq45 37 rfl rfl) qq327 qq192 (Tropic.Mag.twoMark qq5 qq195) :); have qq336 := (fun (qq137 : Tropic.Cmp qq5 qq53 qq15 qq2) => have qq332 := (Tropic.Mag.plus _ _ _ _ qq331 _
     (@Tropic.Mag.plus qq5 qq48 qq195 _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq25 _ (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) (Classical.byContradiction qq207) qq205
     (Tropic.Mag.twoMark qq5 qq195)) _ (@Tropic.Mag.times qq5 qq48 qq195 _ (@Tropic.Mag.weak qq5 qq48 qq195 qq53 qq15 _ (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq137 qq209
     (Tropic.Mag.twoMark qq5 qq195)) 2)) :); have qq333 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq330 _ qq245) _ (Tropic.Mag.plus _ _ _ _ qq247 _ qq332) :); have qq334 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq5 qq48 32 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b) qq328 _ qq333 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); have qq335 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq334 qq252) qq255 :); (Tropic.Mag.finish _ _ qq335 :) :); have qq337 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq336 :); have qq342 := (fun
     (qq136 : ¬Tropic.Promo qq5 false qq15 qq11) => have qq338 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq136 :); have qq339 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2))) qq337 (Tropic.Pack.spot (Nat.pow 37 0)) qq338 :); have qq340 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq48 _ qq15 _ (@Tropic.Lin.rzPlus qq5 qq48 _ (@Tropic.Lin.rzNeg qq5 qq48 _ qq131) _
     (@Tropic.Lin.rzNeg qq5 qq48 _ qq132))) _ qq339 :); (Tropic.Lin.finish qq5 qq48 true qq15 true (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 14)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.spot (Nat.pow 37 0)))) qq340 1
     (@Tropic.checked qq5 qq48 _ 37 rfl rfl) qq135 :) :); have qq343 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq342) :); have qq344 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit qq5 qq48 _
     (@Tropic.Mag.ofMul qq5 qq48 qq45 _ (Tropic.spot_intro qq5 qq48 31 qq45 37 rfl rfl) qq23 _ (Tropic.spot_intro qq5 qq48 19 qq23 37 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq48 32 _ 37 rfl rfl) (Tropic.Op.divRow qq5 qq45
     (Scale.R.val m)) qq328)) :); have qq345 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq265 3) _ (Tropic.Mag.plus _ _ _ _ qq274 _ qq344) :); have qq346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong qq5 qq48 _ _ _ _
     (@Tropic.spot_intro qq5 qq48 32 _ 37 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b) qq328) _ qq277 :); have qq347 := (Tropic.Mag.plus _ _ _ _ qq345 _
     (Tropic.Mag.plus _ _ _ _ qq346 _ qq287) :); have qq348 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq5 qq48 _ _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq36 _ (Tropic.spot_intro qq5 qq48 22 qq36 37 rfl rfl) qq45 _
     (Tropic.spot_intro qq5 qq48 31 qq45 37 rfl rfl) qq327 qq192 (Tropic.Mag.twoMark qq5 (Scale.v G))) _ qq300) _ (@Tropic.Mag.plus qq5 qq48 _ _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq27 _ (Tropic.spot_intro qq5 qq48 21 qq27 37 rfl rfl) qq25 _
     (Tropic.spot_intro qq5 qq48 20 qq25 37 rfl rfl) (Classical.byContradiction qq207) qq205 (Tropic.Mag.twoMark qq5 (Scale.v G))) _ (@Tropic.Mag.times qq5 qq48 _ _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq15 _
     (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq343 qq209 (Tropic.Mag.twoMark qq5 (Scale.v G))) 2)) :); have qq349 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq5 qq48 _ _ qq289 _ (@Tropic.Mag.plus qq5 qq48 _ _ (@Tropic.Mag.strong qq5 qq48 _ _ qq11 _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq127
     (Tropic.Step.cmp_link _ qq53 _ _ qq343 qq209)) _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq38 _ (Tropic.spot_intro qq5 qq48 24 qq38 37 rfl rfl) qq37 _ (Tropic.spot_intro qq5 qq48 23 qq37 37 rfl rfl) qq189 qq161 (Tropic.Mag.twoMark qq5
     (Scale.v G))))) _ qq348 :); have qq350 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) _ _ (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq127 (Tropic.Step.cmp_link _ qq53 _ _ qq343 qq209) _
     (Tropic.Mag.plus _ _ _ _ qq347 _ qq349) (@Tropic.checked qq5 qq48 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq350 :)
   have qq353 := fun (qq134 : Tropic.Promo qq5 true qq2 qq15) => Tropic.Step.promo_sign _ _ _ _ qq134 (Classical.byContradiction qq351)
   have qq354 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 13 qq15 37 rfl rfl) qq353
   have qq355 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) qq354 2
   have qq359 := fun (qq128 : ¬Tropic.Promo qq5 true qq2 qq11) => have qq356 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq128 :); have qq357 := (Tropic.Lin.plus _ _ _ _ _ qq355 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 0))) qq356 :); (Tropic.Lin.finish qq5 qq48 true qq2 true (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 14)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 37 13))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Lin.plus _ _ _ _ _ qq133 _ qq357) 0 (@Tropic.checked qq5 qq48 _ 37 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot qq5 qq44 qq2) (@And.left _ _ (@Q_large _))) :)
   have qq360 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq359)
   have qq361 := Tropic.Step.cmp_link _ qq53 _ _ qq360 (Tropic.Step.cmp_z _ _ _ _ qq111)
   have qq362 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 37 rfl rfl) qq127 qq361 _ (@Tropic.Mag.plus qq5 qq48 _ _ (@Tropic.Mag.strong qq5 qq48 _ qq42 qq6 _
     (Tropic.spot_intro qq5 qq48 1 qq6 37 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq111 qq9) _ (@Tropic.Mag.weak qq5 qq48 _ qq53 qq2 _ (Tropic.spot_intro qq5 qq48 2 qq2 37 rfl rfl) qq11 _
     (Tropic.spot_intro qq5 qq48 0 qq11 37 rfl rfl) qq360 (Tropic.Step.cmp_z _ _ _ _ qq111) (Tropic.Mag.twoMark qq5 (Scale.v G)))) (@Tropic.checked qq5 qq48 _ 37 rfl rfl)
   have qq363 := fun (qq1 : ¬False) => Tropic.Mag.finish _ _ qq362
   exact Classical.byContradiction qq363)
end Silent

theorem ring_pivot (h : Surf wave f X m) (k : Smooth wave X m)
    (b : Ground X) (d : Loud X m) (two : Two V) (p : Pier A) (gate : braid p ∈ f) :
    ∃ (i : A) (s : HFinset A), i ∉ s ∧ s ⊆ pair p ∧ ¬ Quiet m (X {i}) (X s) := by
  by_contra! u
  apply Silent.impossible (p:=p) (f:=f) _ two d
  exact ⟨h,k,b,gate,u _ _ (by (suffices q0 : ∀ {x18 : Type}, ∀ (x19 : Ports x18), @Not (@Membership.mem x18 (Finset x18) _ ({x19.b}) x19.a) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ports (q2 (q4.run i)))
                                    (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Ports ρ.2) (Pier A) _ p _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@snd._proof_1 A p) _ q8 :);
                                    have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (snd p) (fun i =>
                                    ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).b) q7 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (snd p)) _ q10 :);
                                    have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A)
                                    ({snd p}) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => {(q5 i).b}) q7 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ q8 :);
                                    have q14 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) {snd p}) (fst p) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, {(q5 i).b}⟩) (fun i => (q5 i).a) q12 q13 :);
                                    have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => @q0 (q2 (q4.run q16)) (q5 q16) :); have q18 := (Transfer.finish _ _
                                    (Transfer.tr_not _ _ q15) q17 :); (Transfer.doneBase q4.stage _ q18 :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                    (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                  exact Transfer.doneClose _ _ q23); rename_i qc0; clear A qc0 X f ring_pivot h k b d p gate u; intro A p); simp [p.ab]) (by 
                                                            (suffices q0 : ∀ {x18 : Type}, ∀ (x19 : Ports x18), ∀ ⦃i : x18⦄, (@Membership.mem x18 (Finset x18) _ ({x19.b}) i) → @Membership.mem x18 (Finset x18) _ (@insert x18 (Finset x18)
                                                               (@Finset.instInsert x18 (fun a b => Classical.propDecidable (a = b))) x19.a ({x19.b})) i from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q27 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Ports (q2 (q4.run i))) (q6 : Rep q4.stage p q5) => have q22 := (fun (q7 : NSA.Obj.El A) (q8 : Reidx q4.stage)
                                                                  (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
                                                                  (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@snd._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :); have q13 := (@Transfer.Prog.models_push q8.stage
                                                                  ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (snd p) (fun i => ⟨PUnit.unit, q2
                                                                  (q4.run (q8.run i))⟩) (fun i => (q5 (q8.run i)).b) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (snd p)) _ q13 :);
                                                                  have q15 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                  (GermKit.U.standard Type) Transfer.Prog.empty A) ({snd p}) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => {(q5 (q8.run i)).b}) q11 q14 :);
                                                                  have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q15 q10 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :);
                                                                  have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :);
                                                                  have q19 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                  (GermKit.U.standard Type) Transfer.Prog.empty A) (pair p) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun (i : ShelfModel.Sample) => @insert (q2 (q4.run (q8.run i)))
                                                                  (Finset (q2 (q4.run (q8.run i)))) (@Finset.instInsert (q2 (q4.run (q8.run i))) (fun a b => Classical.propDecidable (a = b))) ((q5 (q8.run i)).a)
                                                                  ({(q5 (q8.run i)).b})) q11 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q19 q10 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                  ρ.2 ∈ ρ.1.2) _ _ q20 :); (Transfer.tr_arrow _ _ _ _ q17 q21 :) :); have q23 := (Transfer.tr_all _ _ (fun ⦃i : NSA.Obj.El A⦄ => Membership.mem (γ := NSA.Obj.El
                                                                  (HFinset A)) {snd p} i → i ∈ pair p) (fun (i : ShelfModel.Sample) => fun ⦃x27 : q2 (q4.run i)⦄ => (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _
                                                                  ({(q5 i).b}) x27) → @Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ (@insert (q2 (q4.run i)) (Finset (q2 (q4.run i))) (@Finset.instInsert (q2 (q4.run i))
                                                                  (fun a b => Classical.propDecidable (a = b))) ((q5 i).a) ({(q5 i).b})) x27) (Rep.reidx q3 q4) q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @q0 (q2 (q4.run q24))
                                                                  (q5 q24) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q27 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                                                                exact Transfer.doneClose _ _ q31); rename_i qc0; clear A qc0 X f ring_pivot h k b d p gate u; intro A p); simp),
    u _ _ (by (suffices q0 : ∀ {x18 : Type}, ∀ (x19 : Ports x18), @Not (@Membership.mem x18 (Finset x18) _ ({x19.a}) x19.b) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ports (q2 (q4.run i)))
                    (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Ports ρ.2) (Pier A) _ p _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage
                    ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fst p) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).a) q7 q9 :);
                    have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (fst p)) _ q10 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({fst p}) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => {(q5 i).a}) q7 q11 :);
                    have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@snd._proof_1 A p) _ q8 :); have q14 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) A (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) {fst p}) (snd p) (fun i => ⟨⟨PUnit.unit, q2
                    (q4.run i)⟩, {(q5 i).a}⟩) (fun i => (q5 i).b) q12 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => @q0 (q2 (q4.run q16)) (q5 q16) :);
                    have q18 := (Transfer.finish _ _ (Transfer.tr_not _ _ q15) q17 :); (Transfer.doneBase q4.stage _ q18 :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                    (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                  exact Transfer.doneClose _ _ q23); rename_i qc0; clear A qc0 X f ring_pivot h k b d p gate u; intro A p); simp [p.ab.symm]) (by 
                                                 (suffices q0 : ∀ {x18 : Type}, ∀ (x19 : Ports x18), ∀ ⦃i : x18⦄, (@Membership.mem x18 (Finset x18) _ ({x19.a}) i) → @Membership.mem x18 (Finset x18) _ (@insert x18 (Finset x18)
                                                    (@Finset.instInsert x18 (fun a b => Classical.propDecidable (a = b))) x19.a ({x19.b})) i from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ports
                                                       (q2 (q4.run i))) (q6 : Rep q4.stage p q5) => have q22 := (fun (q7 : NSA.Obj.El A) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i)))
                                                       (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q8.run i)))
                                                       (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :); have q13 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fst p) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => (q5
                                                       (q8.run i)).a) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (fst p)) _ q13 :); have q15 := (@Transfer.Prog.models_push q8.stage
                                                       ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({fst p}) (fun i =>
                                                       ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => {(q5 (q8.run i)).a}) q11 q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q15 q10 :);
                                                       have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 A p) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :); have q19 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                       (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (pair p) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun
                                                       (i : ShelfModel.Sample) => @insert (q2 (q4.run (q8.run i))) (Finset (q2 (q4.run (q8.run i)))) (@Finset.instInsert (q2 (q4.run (q8.run i))) (fun a b => Classical.propDecidable (a = b)))
                                                       ((q5 (q8.run i)).a) ({(q5 (q8.run i)).b})) q11 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q19 q10 :); have q21 := (Transfer.Prog.tr_readProp _
                                                       (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); (Transfer.tr_arrow _ _ _ _ q17 q21 :) :); have q23 := (Transfer.tr_all _ _ (fun ⦃i : NSA.Obj.El A⦄ => Membership.mem (γ := NSA.Obj.El
                                                       (HFinset A)) {fst p} i → i ∈ pair p) (fun (i : ShelfModel.Sample) => fun ⦃x27 : q2 (q4.run i)⦄ => (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _
                                                       ({(q5 i).a}) x27) → @Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ (@insert (q2 (q4.run i)) (Finset (q2 (q4.run i))) (@Finset.instInsert (q2 (q4.run i)) (fun a b =>
                                                       Classical.propDecidable (a = b))) ((q5 i).a) ({(q5 i).b})) x27) (Rep.reidx q3 q4) q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @q0 (q2 (q4.run q24)) (q5 q24) :);
                                                       (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                       (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                                                     exact Transfer.doneClose _ _ q31); rename_i qc0; clear A qc0 X f ring_pivot h k b d p gate u; intro A p); simp),
    u _ _ (ne3 p) (fun _ => id)⟩
