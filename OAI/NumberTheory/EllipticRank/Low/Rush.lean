-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.FilmPi
public import OAI.NumberTheory.EllipticRank.Low.Fast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

def Rush (q : Compiler h.B) (d : h.J → ℝˢ)
    {I : NSA.Obj.{3}} {A : I → r.sig.Wire} (U : ∀ i, Film h (A i)) : Prop :=
  ∀ ⦃K : NSA.Obj.{3}⦄ (u : K → I), IsInternal u →
    ∀ j : K → h.J, IsInternal j →
      q.Fast (fun k => d (j k)) (fun k => (U (u k)).frame (j k))

namespace Rush

variable {q : Compiler h.B} {d e : h.J → ℝˢ}
variable {I : NSA.Obj.{3}}

section
variable {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}

theorem pull (hU : Rush q d U) {K : NSA.Obj.{3}} (u : K → I) (hu : IsInternal u) :
    Rush q d (fun k => U (u k)) :=
  fun _ _ hv => hU _ (hu.comp hv)

theorem relax (hU : Rush q d U) (le : ∀ j, d j ≤ e j) : Rush q e U :=
  fun _ u hu j hj => (hU u hu j hj).relax (fun _ => le _)

theorem legal (hU : Rush q d U) (hA : Legal A) : Legal U := by
  suffices Legal (fun i j => (U i).still j) from
    legal_fun fun K u hu => this.map hu
  suffices p4h : ∀ (I_1 : Probe) (x : NSA.Obj.El ↑I_1 → NSA.Obj.El I), Plot x → ∀ (x_1 : NSA.Obj.El ↑I_1 → NSA.Obj.El h.J), Plot x_1 → Plot fun i => (U (x i)).still (x_1 i) from fun I_1 => plot_fun fun J r_1 x a => plot_fun
    fun J_1 r_2 x_1 a => p4h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex ‹Plot x› r_2) x_1 ‹Plot x_1›
  refine fun K u hu j hj => (?_ : Plot fun i => (U (u i)).still (j i))
  exact plot_iff_legal.mpr ((hU u hu.internal j hj.internal).legal (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) (Plot.app (Plot.asLegal hu J) ‹Plot x›))))

end

variable {P : Probe} (g : I → P)

section
variable (A B : P → r.sig.Wire) {U : ∀ i, Film h (A (g i))}

theorem product {V : ∀ i, Film h (B (g i))}
    (hU : Rush q d U) (hV : Rush q d V)
    (hg : IsInternal g) (hA : Legal A) (hB : Legal B) :
    Rush q (fun j => d j + 4) (fun i => (U i).prod (V i)) := by
  intro K u hu j hj
  simp only [Film.frame_prod]
  dsimp only [core_prod]
  exact (hU u hu j hj).product (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hb := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›))
    (fun k => g (u k))
    (fun p => core (A p)) (fun p => core (B p)) (hV u hu j hj) (hg.comp hu)

theorem inf {V : ∀ i, Film h (A (g i))}
    (hU : Rush q d U) (hV : Rush q d V)
    (hg : IsInternal g) (hA : Legal A) :
    Rush q (fun j => d j + 12) (fun i => U i ⊓ V i) :=
  fun _ u hu j hj => (hU u hu j hj).inf (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) _ (fun p => core (A p)) (hV u hu j hj) (hg.comp hu)

theorem io (f : ∀ p, r.sig.Arr (A p) (B p))
    (hU : Rush q d U) (low : Rush q d (fun p => (⊥ : Film h (B p))))
    (hg : IsInternal g) (hA : Legal A) (hB : Legal B)
    (hf : Legal f) :
    Rush q (fun j => d j + 12) (fun i => (U i).image (f (g i))) ∧
    Rush q (fun j => d j + 12) (fun i => (U i).ker (f (g i))) := by
  constructor
  · intro K u hu j hj
    simp only [Film.frame_image]
    have n := (hU u hu j hj).image (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hb := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›))
      (hf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_up J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) _ (fun p => core (A p)) (fun p => core (B p))
      (fun p => up (f p)) (hg.comp hu)
    exact (n.sup (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›)) _ (fun p => core (B p))
      ((low _ (hg.comp hu) j hj).relax (by intro; linarith))
      (hg.comp hu)).relax (by intro; linarith)
  · intro K u hu j hj
    simp only [Film.frame_ker]
    exact (hU u hu j hj).whereIn (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hb := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›))
      (hf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_up J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) _ (fun p => core (A p)) (fun p => core (B p))
      (fun p => up (f p)) (low _ (hg.comp hu) j hj) (hg.comp hu)

end

theorem montage (A : P → r.sig.Wire) {U : ∀ i, Film h (A (g i))}
    (hU : Rush q d U) (hg : IsInternal g)
    (D : ℝˢ) (pos : 0 ≤ D) (le : ∀ j, d j ≤ D) (hA : Legal A) :
    q.Fast (fun _ => D + 4) (fun i => (U i).montage.zone) := by
  simp only [Film.montage_zone]
  exact q.fast_pi (hD := by exact fun I => plot_fun fun J r_1 x a => legal_auto h.J J) (hA := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (legal_core J_1) (Plot.app (hA J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) g (fun p (_ : h.J) => core (A p)) _ (fun _ => pos)
    (fun u hu j hj => (hU u hu j hj.internal).relax (fun _ => le _)) hg

theorem pi {D : P → NSA.Obj.{0}} [∀ p, r.L.Small (D p)] (A : ∀ p, D p → r.sig.Wire)
    (U : ∀ i k, Film h (A (g i) k))
    (hU : ∀ {K : NSA.Obj.{3}} (u : K → I), IsInternal u →
      ∀ k : ∀ x, D (g (u x)), Boxed k → Rush q d (fun x => U (u x) (k x)))
    (leg : ∀ i, Legal (U i))
    (pos : ∀ j, 0 ≤ d j)
    (hg : IsInternal g) (hD : Legal D) (hA : Legal A) :
    Rush q (fun j => d j + 4) (fun i => Film.pi (U i)) := by
  intro K u hu j hj
  have a (i) : Legal (A (g i)) := by exact fun I => Plot.app (hA I) (legal_auto (g i) I)
  simp only [Film.frame_pi (a _) (leg _)]
  dsimp only [core_pi]

  refine q.fast_pi (hD := by exact fun I => hD I) (hA := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (legal_core J_1) (Plot.app (Plot.app (hA J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) _ (fun p k => core (A p k)) _ (fun _ => pos _) ?_ (hg.comp hu)
  intro M v hv k hk
  exact hU _ (hu.comp hv) k hk (fun _ => _) (by (set_option backward.isDefEq.respectTransparency false in
                                                 have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 M qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                   (GermKit.U.standard (Type 3)) _ M _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                   (Type 3)) _ M _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq23 := (fun (qq7 : NSA.Obj.El (Arr M M)) (qq8 : Reidx qq1)
                                                   (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → qq2 (qq8.run i)) (qq10 : Rep qq8.stage qq7 qq9) => have qq21 := (fun (qq11 : NSA.Obj.El M) (qq12 : Reidx qq8.stage)
                                                   (qq13 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq12.run i))) (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                   (Type 3)) _ M _ (fun i => qq2 (qq8.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type 3) (GermKit.U.standard (Type 3)) _ M _ (fun i => qq2 (qq8.run (qq12.run i))) qq15 (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.1.2 → ρ.2) (Arr M M) _ qq7 _ (fun i => qq9 (qq12.run i)) qq16 (Rep.reidx qq10 qq12) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) M _ qq11 _ qq13 qq17 qq14 :);
                                                   have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 M M qq7 qq11) _ qq18 :); (Transfer.tr_eq _ _ _ (ieval qq7 qq11) _ _ qq14 qq19 :) :); (Transfer.tr_all _ _ (fun i =>
                                                   i = ieval qq7 i) (fun i i_1 => i_1 = qq9 i i_1) (Rep.reidx qq3 qq8) qq21 :) :); have qq24 := (@Transfer.tr_ex qq1 (Arr M M) (fun i => qq2 i → qq2 i) (fun g =>
                                                   ∀ (i : NSA.Obj.El M), i = ieval g i) (fun i g => ∀ (i_1 : qq2 i), i_1 = g i_1) qq6 qq23 :); have qq27 := (fun (qq25 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq25) (qq2 qq25) (fun i =>
                                                   i) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq24 qq27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq29 :)
                                                 exact AutoInt.of_spec (Transfer.doneClose _ _ qq31))) _ (hj.comp hv)

theorem split {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}
    (p p' : IPred I) (cp : ∀ i, i ∈ p' ↔ i ∉ p)
    (l : Rush q d (fun x : ISub p => U (ival x)))
    (rgt : Rush q d (fun x : ISub p' => U (ival x))) :
    Rush q d U := by
  intro K u hu j hj
  obtain ⟨u,rfl⟩ := hu
  have half (p : IPred I) (l : Rush q d (fun x : ISub p => U (ival x))) :
      q.Fast (fun x : ISub (icomp p u) => d (j (ival x)))
        (fun x => (U (u (ival x))).frame (j (ival x))) := by
    obtain ⟨v,hv⟩ : ∃ v : ISub (icomp p u) ⟶ᵢ ISub p,
        ∀ x, ival (v x) = u (ival x) := by
      (suffices qqq0 : ∀ ⦃K : Type 3⦄ {I : Type 3} (p : I → Prop) (u : K → I), ∃ (v : Subtype (p ∘ u) → Subtype p), ∀ (x : Subtype (p ∘ u)), (v x).val = u x.val from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq4 := GermKit.U.standard (Type 3)
          let qq8 := fixed Prop
          let qq26 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) qq4 Transfer.Prog.empty K
          let qq29 := ISub (icomp p u)
          let qq34 := Arr qq29 (ISub p)
          have qq89 := fun (qq1 : ShelfModel.Stage) => have qq87 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 K qq2) => have qq85 := (fun (qq5 : ShelfModel.Sample → Type 3) (qq6 : Rep qq1 I qq5) =>
            have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq7
            (@Transfer.tr_std qq1 Type Prop) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq84 := (fun (qq11 : Reidx qq1) (qq12 : (i : ShelfModel.Sample) → qq5 (qq11.run i) → Prop)
            (qq13 : Rep qq11.stage p qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run i)) (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx qq3 qq11) :);
            have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run i)) qq14 (Rep.reidx qq6 qq11) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq83 := (fun
            (qq17 : Reidx qq11.stage) (qq18 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq17.run i)) → qq5 (qq11.run (qq17.run i))) (qq19 : Rep qq17.stage u qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _
            (fun i => qq2 (qq11.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq3 qq11) qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run
            (qq17.run i))) qq20 (Rep.reidx (Rep.reidx qq6 qq11) qq17) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq21 (@Transfer.tr_std qq17.stage Type Prop) :);
            have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq8) _ p _ (fun i => qq12 (qq17.run i)) qq22 (Rep.reidx qq13 qq17) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
            (Arr K I) _ u _ qq18 qq23 qq19 :); have qq25 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq8 p u) _ qq24 :); have qq27 := (@Transfer.Prog.models_push qq17.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop)
            (IPred K) qq26 (icomp p u) (fun i => ⟨PUnit.unit, qq2 (qq11.run (qq17.run i))⟩) (fun i => qq12 (qq17.run i) ∘ qq18 i) qq20 qq25 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq27 :);
            have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq29 _ (fun i => Subtype (qq12 (qq17.run i) ∘ qq18 i)) (@Transfer.Prog.models_empty qq17.stage) qq28 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ =>
            Type 3) qq4 _ (ISub p) _ (fun i => Subtype (qq12 (qq17.run i))) qq30 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _
            (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq6 qq11) qq17)) (Rep.reidx qq13 qq17))) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq77 := (fun
            (qq33 : NSA.Obj.El qq34) (qq35 : Reidx qq17.stage) (qq36 : (i : ShelfModel.Sample) → Subtype (qq12 (qq17.run (qq35.run i)) ∘ qq18 (qq35.run i)) → Subtype (qq12 (qq17.run (qq35.run i)))) (qq37 : Rep qq35.stage qq33 qq36) =>
            have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq11) qq17) qq35 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run (qq35.run i))))
            (@Transfer.Prog.models_empty qq35.stage) qq38 :); have qq40 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq11) qq17) qq35 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run (qq17.run
            (qq35.run i)))) qq39 qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq41 (@Transfer.tr_std qq35.stage Type Prop) :); have qq43 := (Transfer.Prog.models_push _
            (fun ρ => ρ.1.2 → ρ.2) (Arr I qq8) _ p _ (fun i => qq12 (qq17.run (qq35.run i))) qq42 (Rep.reidx (Rep.reidx qq13 qq17) qq35) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr K I) _ u _ (fun i =>
            qq18 (qq35.run i)) qq43 (@Rep.reidx _ _ _ u qq18 qq19 qq35) :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq8 p u) _ qq44 :); have qq46 := (@Transfer.Prog.models_push qq35.stage
            ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred K) qq26 (icomp p u) (fun i => ⟨PUnit.unit, qq2 (qq11.run (qq17.run (qq35.run i)))⟩) (fun i => qq12 (qq17.run (qq35.run i)) ∘ qq18 (qq35.run i)) qq39 qq45 :);
            have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq46 :); have qq75 := (fun (qq48 : NSA.Obj.El qq29) (qq49 : Reidx qq35.stage) (qq50 : (i : ShelfModel.Sample) → Subtype (qq12 (qq17.run (qq35.run
            (qq49.run i))) ∘ qq18 (qq35.run (qq49.run i)))) (qq51 : Rep qq49.stage qq48 qq50) => have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run (qq35.run (qq49.run i)))))
            (@Transfer.Prog.models_empty qq49.stage) (Rep.reidx qq38 qq49) :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run (qq17.run (qq35.run (qq49.run i))))) qq52 (Rep.reidx qq40 qq49) :);
            have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq53 (@Transfer.tr_std qq49.stage Type Prop) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
            (Arr I qq8) _ p _ (fun i => qq12 (qq17.run (qq35.run (qq49.run i)))) qq54 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx qq13 qq17) qq35) qq49) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2)
            (Arr K I) _ u _ (fun i => qq18 (qq35.run (qq49.run i))) qq55 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u qq18 qq19 qq35) qq49) :); have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq8 p u) _ qq56 :);
            have qq58 := (@Transfer.Prog.models_push qq49.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred K) qq26 (icomp p u) (fun i => ⟨PUnit.unit, qq2 (qq11.run (qq17.run (qq35.run (qq49.run i))))⟩) (fun i => qq12 (qq17.run
            (qq35.run (qq49.run i))) ∘ qq18 (qq35.run (qq49.run i))) qq52 qq57 :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq29 _
            (fun i => Subtype (qq12 (qq17.run (qq35.run (qq49.run i))) ∘ qq18 (qq35.run (qq49.run i)))) (@Transfer.Prog.models_empty qq49.stage) qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ (ISub p) _ (fun i =>
            Subtype (qq12 (qq17.run (qq35.run (qq49.run i))))) qq60 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _
            (@Transfer.Prog.models_empty qq49.stage) (Rep.reidx qq40 qq49)) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx qq13 qq17) qq35) qq49))) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq34 _ qq33 _ (fun i =>
            qq36 (qq49.run i)) qq61 (@Rep.reidx _ qq34 _ qq33 qq36 qq37 qq49) :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq29 _ qq48 _ qq50 qq62 qq51 :); have qq64 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 qq29 (ISub p) qq33 qq48) _ qq63 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run (qq17.run (qq35.run (qq49.run i))))) (@Transfer.Prog.models_empty qq49.stage)
            (Rep.reidx qq40 qq49) :); have qq66 := (Rep.reidx (Rep.reidx (Rep.reidx qq13 qq17) qq35) qq49 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => qq12 (qq17.run (qq35.run
            (qq49.run i)))) qq65 qq66 :); have qq68 := (@Transfer.Prog.models_push qq49.stage ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ =>
            ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) qq4 Transfer.Prog.empty I) p) (ieval qq33 qq48) (fun i => ⟨⟨PUnit.unit, qq5 (qq11.run (qq17.run (qq35.run (qq49.run i))))⟩, qq12 (qq17.run (qq35.run
            (qq49.run i)))⟩) (fun i => qq36 (qq49.run i) (qq50 i)) qq67 qq64 :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p (ieval qq33 qq48)) _ qq68 :); have qq70 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ival._proof_1 K (icomp p u) qq48) _ (@Transfer.Prog.models_push _ _ _ qq29 _ qq48 _ qq50 qq58 qq51) :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K I) _ u _ (fun i => qq18 (qq35.run
            (qq49.run i))) qq53 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u qq18 qq19 qq35) qq49) :); have qq72 := (@Transfer.Prog.models_push qq49.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) K
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr K I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) qq4 qq26 I) u) (ival qq48) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq11.run
            (qq17.run (qq35.run (qq49.run i))))⟩, qq5 (qq11.run (qq17.run (qq35.run (qq49.run i))))⟩, qq18 (qq35.run (qq49.run i))⟩) (fun i => (qq50 i).val) qq71 qq70 :); have qq73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K I u
            (ival qq48)) _ qq72 :); (Transfer.tr_eq _ _ (ival (ieval qq33 qq48)) (ieval u (ival qq48)) _ _ qq69 qq73 :) :); (@Transfer.tr_all qq35.stage qq29 (fun i => Subtype (qq12 (qq17.run (qq35.run i)) ∘ qq18 (qq35.run i))) (fun x =>
            ival (ieval qq33 x) = ieval u (ival x)) (fun i x => (qq36 i x).val = qq18 (qq35.run i) x.val) qq47 qq75 :) :); have qq78 := (@Transfer.tr_ex qq17.stage qq34 (fun i => Subtype (qq12 (qq17.run i) ∘ qq18 i) → Subtype (qq12
            (qq17.run i))) (fun v => ∀ (x : NSA.Obj.El qq29), ival (ieval v x) = ieval u (ival x)) (fun i v => ∀ (x : Subtype (qq12 (qq17.run i) ∘ qq18 i)), (v x).val = qq18 i x.val) qq32 qq77 :); have qq81 := (fun
            (qq79 : ShelfModel.Sample) => @qqq0 (qq2 (qq11.run (qq17.run qq79))) (qq5 (qq11.run (qq17.run qq79))) (qq12 (qq17.run qq79)) (qq18 qq79) :); (Transfer.doneBase qq17.stage _ (Transfer.finish _ _ qq78 qq81) :) :);
            (Transfer.discharge _ _ (Arr K I) _ _ qq16 qq83 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq10 qq84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq85 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq87 :)
          exact Transfer.doneClose _ _ qq89); rename_i qqc1 qqc0; clear I split A U qqc1 p' cp qqc0 rgt K j hj u p l; intro K I p u); exact ⟨fun x => ⟨u x.val,x.property⟩,fun _ => rfl⟩
    let Goal (i : ISub (icomp p u) → I) := q.Fast (fun x => d (j (ival x)))
      (fun x => (U (i x)).frame (j (ival x)))
    change Goal _
    rw [← funext hv]
    exact l _ (isInternal_arr v) _ (hj.comp (by (set_option backward.isDefEq.respectTransparency false in
                                                 let qq4 := GermKit.U.standard (Type 3)
                                                 let qq8 := fixed Prop
                                                 let qq26 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) qq4 Transfer.Prog.empty K
                                                 let qq29 := ISub (icomp p u)
                                                 let qq34 := Arr qq29 K
                                                 have qq81 := fun (qq1 : ShelfModel.Stage) => have qq79 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 K qq2) => have qq77 := (fun (qq5 : ShelfModel.Sample → Type 3)
                                                   (qq6 : Rep qq1 I qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq9 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq7 (@Transfer.tr_std qq1 Type Prop) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :);
                                                   have qq76 := (fun (qq11 : Reidx qq1) (qq12 : (i : ShelfModel.Sample) → qq5 (qq11.run i) → Prop) (qq13 : Rep qq11.stage p qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type 3) qq4 _ K _ (fun i => qq2 (qq11.run i)) (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx qq3 qq11) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _
                                                   (fun i => qq5 (qq11.run i)) qq14 (Rep.reidx qq6 qq11) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq75 := (fun (qq17 : Reidx qq11.stage)
                                                   (qq18 : (i : ShelfModel.Sample) → qq2 (qq11.run (qq17.run i)) → qq5 (qq11.run (qq17.run i))) (qq19 : Rep qq17.stage u qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq3 qq11) qq17) :); have qq21 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run (qq17.run i))) qq20 (Rep.reidx (Rep.reidx qq6 qq11) qq17) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq21 (@Transfer.tr_std qq17.stage Type Prop) :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq8) _ p _
                                                   (fun i => qq12 (qq17.run i)) qq22 (Rep.reidx qq13 qq17) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr K I) _ u _ qq18 qq23 qq19 :);
                                                   have qq25 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq8 p u) _ qq24 :); have qq27 := (@Transfer.Prog.models_push qq17.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop)
                                                   (IPred K) qq26 (icomp p u) (fun i => ⟨PUnit.unit, qq2 (qq11.run (qq17.run i))⟩) (fun i => qq12 (qq17.run i) ∘ qq18 i) qq20 qq25 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   Subtype ρ.2) _ _ qq27 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ qq29 _ (fun i => Subtype (qq12 (qq17.run i) ∘ qq18 i))
                                                   (@Transfer.Prog.models_empty qq17.stage) qq28 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run i))) qq30 (Rep.reidx
                                                   (Rep.reidx qq3 qq11) qq17) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq69 := (fun (qq33 : NSA.Obj.El qq34) (qq35 : Reidx qq17.stage)
                                                   (qq36 : (i : ShelfModel.Sample) → Subtype (qq12 (qq17.run (qq35.run i)) ∘ qq18 (qq35.run i)) → qq2 (qq11.run (qq17.run (qq35.run i)))) (qq37 : Rep qq35.stage qq33 qq36) =>
                                                   have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq11) qq17) qq35 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run
                                                   (qq35.run i)))) (@Transfer.Prog.models_empty qq35.stage) qq38 :); have qq40 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq11) qq17) qq35 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Type 3) qq4 _ I _ (fun i => qq5 (qq11.run (qq17.run (qq35.run i)))) qq39 qq40 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i =>
                                                   Prop) qq41 (@Transfer.tr_std qq35.stage Type Prop) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq8) _ p _ (fun i => qq12 (qq17.run (qq35.run i))) qq42
                                                   (Rep.reidx (Rep.reidx qq13 qq17) qq35) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr K I) _ u _ (fun i => qq18 (qq35.run i)) qq43
                                                   (@Rep.reidx _ _ _ u qq18 qq19 qq35) :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq8 p u) _ qq44 :); have qq46 := (@Transfer.Prog.models_push qq35.stage
                                                   ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred K) qq26 (icomp p u) (fun i => ⟨PUnit.unit, qq2 (qq11.run (qq17.run (qq35.run i)))⟩) (fun i => qq12 (qq17.run (qq35.run i)) ∘ qq18
                                                   (qq35.run i)) qq39 qq45 :); have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq46 :); have qq67 := (fun (qq48 : NSA.Obj.El qq29) (qq49 : Reidx qq35.stage)
                                                   (qq50 : (i : ShelfModel.Sample) → Subtype (qq12 (qq17.run (qq35.run (qq49.run i))) ∘ qq18 (qq35.run (qq49.run i)))) (qq51 : Rep qq49.stage qq48 qq50) =>
                                                   have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run (qq35.run (qq49.run i))))) (@Transfer.Prog.models_empty qq49.stage)
                                                   (Rep.reidx qq38 qq49) :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq5 (qq11.run (qq17.run (qq35.run (qq49.run i))))) qq52 (Rep.reidx qq40 qq49) :);
                                                   have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq8 _ (fun i => Prop) qq53 (@Transfer.tr_std qq49.stage Type Prop) :);
                                                   have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qq8) _ p _ (fun i => qq12 (qq17.run (qq35.run (qq49.run i)))) qq54 (@Rep.reidx _ _ _ p _ (Rep.reidx
                                                   (Rep.reidx qq13 qq17) qq35) qq49) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr K I) _ u _ (fun i => qq18 (qq35.run (qq49.run i))) qq55
                                                   (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u qq18 qq19 qq35) qq49) :); have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq8 p u) _ qq56 :);
                                                   have qq58 := (@Transfer.Prog.models_push qq49.stage ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Prop) (IPred K) qq26 (icomp p u) (fun i => ⟨PUnit.unit, qq2 (qq11.run (qq17.run (qq35.run
                                                   (qq49.run i))))⟩) (fun i => qq12 (qq17.run (qq35.run (qq49.run i))) ∘ qq18 (qq35.run (qq49.run i))) qq52 qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Subtype ρ.2) qq29 _ qq48 _ qq50 qq58 qq51 :); have qq60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 K (icomp p u) qq48) _ qq59 :); have qq61 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type 3) qq4 _ qq29 _ (fun i => Subtype (qq12 (qq17.run (qq35.run (qq49.run i))) ∘ qq18 (qq35.run (qq49.run i)))) (@Transfer.Prog.models_empty qq49.stage)
                                                   (@Transfer.Prog.rep_readType _ _ _ _ _ qq58) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq2 (qq11.run (qq17.run (qq35.run (qq49.run i))))) qq61
                                                   (Rep.reidx qq38 qq49) :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq34 _ qq33 _ (fun i => qq36 (qq49.run i)) qq62 (Rep.reidx qq37 qq49) :);
                                                   have qq64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq29 _ qq48 _ qq50 qq63 qq51 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq29 K qq33 qq48) _ qq64 :);
                                                   (Transfer.tr_eq _ _ (ival qq48) (ieval qq33 qq48) _ _ qq60 qq65 :) :); (@Transfer.tr_all qq35.stage qq29 (fun i => Subtype (qq12 (qq17.run (qq35.run i)) ∘ qq18 (qq35.run i))) (fun i =>
                                                   ival i = ieval qq33 i) (fun i i_1 => i_1.val = qq36 i i_1) qq47 qq67 :) :); have qq70 := (@Transfer.tr_ex qq17.stage qq34 (fun i => Subtype (qq12 (qq17.run i) ∘ qq18 i) → qq2 (qq11.run
                                                   (qq17.run i))) (fun g => ∀ (i : NSA.Obj.El qq29), ival i = ieval g i) (fun i g => ∀ (i_1 : Subtype (qq12 (qq17.run i) ∘ qq18 i)), i_1.val = g i_1) qq32 qq69 :); have qq73 := (fun
                                                   (qq71 : ShelfModel.Sample) => @AutoInt.solve (Subtype (qq12 (qq17.run qq71) ∘ qq18 qq71)) (qq2 (qq11.run (qq17.run qq71))) Subtype.val :); (Transfer.doneBase qq17.stage _
                                                   (Transfer.finish _ _ qq70 qq73) :) :); (Transfer.discharge _ _ (Arr K I) _ _ qq16 qq75 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq10 qq76 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                   (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq79 :)
                                                 exact AutoInt.of_spec (Transfer.doneClose _ _ qq81))))
  exact q.split (icomp p u) (icomp p' u)
    (by (suffices qqq0 : ∀ {I : Type 3} (p' p : I → Prop), (∀ (i : I), p' i ↔ ¬p i) → ∀ ⦃K : Type 3⦄ (u : K → I) (i : K), (p' ∘ u) i ↔ ¬(p ∘ u) i from (by
            set_option backward.isDefEq.respectTransparency false in
            let qq4 := GermKit.U.standard (Type 3)
            let qq6 := fixed Prop
            let qq25 := Arr I qq6
            let qq61 := Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) qq4 Transfer.Prog.empty K) qq6
            have qq90 := fun (qq1 : ShelfModel.Stage) => have qq88 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ qq2
              (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq5 (@Transfer.tr_std qq1 Type Prop) :);
              have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq87 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → Prop) (qq11 : Rep qq9.stage p' qq10) =>
              have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq2 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type)
              (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq12 (@Transfer.tr_std qq9.stage Type Prop) :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq86 := (fun (qq15 : Reidx qq9.stage)
              (qq16 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq15.run i)) → Prop) (qq17 : Rep qq15.stage p qq16) => have qq37 := (fun (qq18 : NSA.Obj.El I) (qq19 : Reidx qq15.stage) (qq20 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq15.run
              (qq19.run i)))) (qq21 : Rep qq19.stage qq18 qq20) => have qq22 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq15) qq19 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq2 (qq9.run (qq15.run
              (qq19.run i)))) (@Transfer.Prog.models_empty qq19.stage) qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq23 (@Transfer.tr_std qq19.stage Type Prop) :);
              have qq26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq25 _ p' _ (fun i => qq10 (qq15.run (qq19.run i))) qq24 (Rep.reidx (Rep.reidx qq11 qq15) qq19) :); have qq27 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.1.2) I _ qq18 _ qq20 qq26 qq21 :); have qq28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 p' qq18) _ qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval p' qq18) _ (fun i => qq10
              (qq15.run (qq19.run i)) (qq20 i)) (@Transfer.Prog.models_empty qq19.stage) qq28 :); have qq30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 → ρ.2) qq25 _ p _ (fun i => qq16 (qq19.run i)) qq24 (Rep.reidx qq17 qq19) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq18 _ qq20 qq31 qq21 :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _
              (@ieval._proof_1 I qq6 p qq18) _ qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval p qq18) _ (fun i => qq16 (qq19.run i) (qq20 i)) (@Transfer.Prog.models_empty qq19.stage) qq33 :);
              have qq35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq34 :); (Transfer.tr_iff (qq18 ∈ p') _ _ _ qq30 (Transfer.tr_not (qq18 ∈ p) _ qq35) :) :); have qq38 := (Transfer.tr_all _ _ (fun i => i ∈ p' ↔ i ∉ p) (fun i i_1 =>
              qq10 (qq15.run i) i_1 ↔ ¬qq16 i i_1) (Rep.reidx (Rep.reidx qq3 qq9) qq15) qq37 :); have qq85 := (fun (qq39 : Reidx qq15.stage) (qq40 : ∀ (i : ShelfModel.Sample) (i_1 : qq2 (qq9.run (qq15.run (qq39.run i)))), qq10 (qq15.run
              (qq39.run i)) i_1 ↔ ¬qq16 (qq39.run i) i_1) => have qq44 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq15) qq39 :); have qq83 := (fun (qq41 : ShelfModel.Sample → Type 3) (qq42 : Rep qq39.stage K qq41) =>
              have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ qq41 (@Transfer.Prog.models_empty qq39.stage) qq42 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq2 (qq9.run
              (qq15.run (qq39.run i)))) qq43 qq44 :); have qq46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq45 :); have qq82 := (fun (qq47 : Reidx qq39.stage) (qq48 : (i : ShelfModel.Sample) → qq41 (qq47.run i) → qq2
              (qq9.run (qq15.run (qq39.run (qq47.run i))))) (qq49 : Rep qq47.stage u qq48) => have qq76 := (fun (qq50 : NSA.Obj.El K) (qq51 : Reidx qq47.stage) (qq52 : (i : ShelfModel.Sample) → qq41 (qq47.run (qq51.run i)))
              (qq53 : Rep qq51.stage qq50 qq52) => have qq54 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ K _ (fun i => qq41 (qq47.run (qq51.run i))) (@Transfer.Prog.models_empty qq51.stage) (Rep.reidx
              (Rep.reidx qq42 qq47) qq51) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type 3) qq4 _ I _ (fun i => qq2 (qq9.run (qq15.run (qq39.run (qq47.run (qq51.run i)))))) qq54 (@Rep.reidx _ qq4 _ I _
              (@Rep.reidx _ qq4 _ I _ qq44 qq47) qq51) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq55 (@Transfer.tr_std qq51.stage Type Prop) :);
              have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq25 _ p' _ (fun i => qq10 (qq15.run (qq39.run (qq47.run (qq51.run i))))) qq56 (@Rep.reidx _ _ _ p' _ (@Rep.reidx _ _ _ p' _ (@Rep.reidx _ _ _ p' _
              (Rep.reidx qq11 qq15) qq39) qq47) qq51) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr K I) _ u _ (fun i => qq48 (qq51.run i)) qq57 (@Rep.reidx _ _ _ u qq48 qq49 qq51) :);
              have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq6 p' u) _ qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq54
              (@Transfer.tr_std qq51.stage Type Prop) :); have qq62 := (@Transfer.Prog.models_push qq51.stage ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr K qq6) qq61 (icomp p' u) (fun i => ⟨⟨PUnit.unit, qq41
              (qq47.run (qq51.run i))⟩, Prop⟩) (fun i => qq10 (qq15.run (qq39.run (qq47.run (qq51.run i)))) ∘ qq48 (qq51.run i)) qq60 qq59 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) K _ qq50 _ qq52 qq62 qq53 :);
              have qq64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K qq6 (icomp p' u) qq50) _ qq63 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval (icomp p' u) qq50) _ (fun i => (qq10 (qq15.run
              (qq39.run (qq47.run (qq51.run i)))) ∘ qq48 (qq51.run i)) (qq52 i)) (@Transfer.Prog.models_empty qq51.stage) qq64 :); have qq66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq65 :);
              have qq67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq25 _ p _ (fun i => qq16 (qq39.run (qq47.run (qq51.run i)))) qq56 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
              (@Rep.reidx _ _ _ p qq16 qq17 qq39) qq47) qq51) :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr K I) _ u _ (fun i => qq48 (qq51.run i)) qq67 (@Rep.reidx _ _ _ u qq48 qq49 qq51) :);
              have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 K I qq6 p u) _ qq68 :); have qq70 := (@Transfer.Prog.models_push qq51.stage ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr K qq6) qq61
              (icomp p u) (fun i => ⟨⟨PUnit.unit, qq41 (qq47.run (qq51.run i))⟩, Prop⟩) (fun i => qq16 (qq39.run (qq47.run (qq51.run i))) ∘ qq48 (qq51.run i)) qq60 qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.1.2) K _ qq50 _ qq52 qq70 qq53 :); have qq72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K qq6 (icomp p u) qq50) _ qq71 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval
              (icomp p u) qq50) _ (fun i => (qq16 (qq39.run (qq47.run (qq51.run i))) ∘ qq48 (qq51.run i)) (qq52 i)) (@Transfer.Prog.models_empty qq51.stage) qq72 :); have qq74 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq73 :);
              (Transfer.tr_iff (qq50 ∈ icomp p' u) _ _ _ qq66 (Transfer.tr_not (qq50 ∈ icomp p u) _ qq74) :) :); have qq77 := (Transfer.tr_all _ _ (fun i => i ∈ icomp p' u ↔ i ∉ icomp p u) (fun i i_1 => (qq10 (qq15.run (qq39.run
              (qq47.run i))) ∘ qq48 i) i_1 ↔ ¬(qq16 (qq39.run (qq47.run i)) ∘ qq48 i) i_1) (Rep.reidx qq42 qq47) qq76 :); have qq80 := (fun (qq78 : ShelfModel.Sample) => @qqq0 _ _ _ (qq40 (qq47.run qq78)) (qq41 (qq47.run qq78))
              (qq48 qq78) :); (Transfer.doneBase qq47.stage _ (Transfer.finish _ _ qq77 qq80) :) :); (Transfer.discharge _ _ (Arr K I) _ _ qq46 qq82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq39.stage (Type 4)
              (Type 3)) qq83 :) :); (Transfer.dischargeProof _ _ _ cp _ qq38 qq85 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq14 qq86 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq8 qq87 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq88 :)
            exact Transfer.doneClose _ _ qq90); clear I split A U p p' cp l rgt K j hj u half; intro I p' p cp K u); exact fun _ => cp _) (half _ l) (half _ rgt)

end Rush
