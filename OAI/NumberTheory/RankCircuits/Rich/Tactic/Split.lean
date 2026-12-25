-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichRules
universe u v

section

variable {I : Obj.{u}} (α : I → Sort v)

/-- Generic (nondependent) ite rule. -/
def IfRule (P : (∀ i, α i) → Prop) :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)] (x y : ∀ i, α i),
    IsPredicate p → P x → P y →
    P (fun i => if p i then x i else y i)

variable (P : ∀ (J : Obj.{u}) (r : J → I), (∀ j, α (r j)) → Prop)

/-- Generic dite rule. Roughly: for a family built by cases (internal
predicate), it suffices to handle each branch after internal reindexing
to land in that case. -/
def DifRule :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)]
    (x : ∀ i, p i → α i) (y : ∀ i, ¬p i → α i),
    IsPredicate p →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, p (r j),
      P J r (fun j => x (r j) (h j))) →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, ¬p (r j),
      P J r (fun j => y (r j) (h j))) →
    P I (fun i => i) (fun i => if h : p i then x i h else y i h)

variable {α P}

theorem DifRule.of_split (split : ∀ (q : IPred I) {x : ∀ i, α i},
    P (ISub q) ival (fun a => x (ival a)) →
    P (ISub (otherSide q)) ival (fun a => x (ival a)) →
    P I (fun i => i) x) : DifRule α P := by
  rintro p _ x y ⟨q,hq⟩ l r
  apply split q
  · have h : ∀ a : ISub q, p (ival a) := fun a => (hq _).mpr (ival_mem a)
    simpa only [dif_pos (h _)] using l _ ival (by (set_option backward.isDefEq.respectTransparency false in
                                                   let qq4 := GermKit.U.standard (Type u)
                                                   have qq50 := fun (qq1 : ShelfModel.Stage) => have qq48 := (fun (qq2 : ShelfModel.Sample → Type u) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type u) qq4 _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq5
                                                     (@Transfer.tr_std qq1 Type Prop) :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq6 :); have qq47 := (fun (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2
                                                     (qq8.run i) → Prop) (qq10 : Rep qq8.stage q qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run i))
                                                     (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ qq9 qq11 qq10 :);
                                                     have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ (ISub q) _ (fun i => Subtype (qq9 i))
                                                     (@Transfer.Prog.models_empty qq8.stage) qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run i)) qq14 (Rep.reidx qq3 qq8) :);
                                                     have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq41 := (fun (qq17 : Obj.El (Arr (ISub q) I)) (qq18 : Reidx qq8.stage)
                                                     (qq19 : (i : ShelfModel.Sample) → Subtype (qq9 (qq18.run i)) → qq2 (qq8.run (qq18.run i))) (qq20 : Rep qq18.stage qq17 qq19) => have qq21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type u) qq4 _ I _ (fun i => qq2 (qq8.run (qq18.run i))) (@Transfer.Prog.models_empty qq18.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq18) :); have qq22 := (Transfer.Prog.models_push _
                                                     (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq9 (qq18.run i)) qq21 (Rep.reidx qq10 qq18) :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq22 :);
                                                     have qq39 := (fun (qq24 : Obj.El (ISub q)) (qq25 : Reidx qq18.stage) (qq26 : (i : ShelfModel.Sample) → Subtype (qq9 (qq18.run (qq25.run i)))) (qq27 : Rep qq25.stage qq24 qq26) =>
                                                     have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq8) qq18) qq25 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run (qq18.run
                                                     (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq9 (qq18.run
                                                     (qq25.run i))) qq29 (Rep.reidx (Rep.reidx qq10 qq18) qq25) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q) _ qq24 _ qq26 qq30 qq27 :);
                                                     have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q qq24) _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ (ISub q) _ (fun i => Subtype (qq9
                                                     (qq18.run (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq30) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _
                                                     (fun i => qq2 (qq8.run (qq18.run (qq25.run i)))) qq33 qq28 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub q) I) _ qq17 _ (fun i => qq19 (qq25.run i)) qq34
                                                     (Rep.reidx qq20 qq25) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ISub q) _ qq24 _ qq26 qq35 qq27 :); have qq37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                                                     (ISub q) I qq17 qq24) _ qq36 :); (Transfer.tr_eq _ _ (ival qq24) (ieval qq17 qq24) _ _ qq32 qq37 :) :); (Transfer.tr_all (ISub q) _ (fun i => ival i = ieval qq17 i) (fun i i_1 =>
                                                     i_1.val = qq19 i i_1) qq23 qq39 :) :); have qq42 := (@Transfer.tr_ex qq8.stage (Arr (ISub q) I) (fun i => Subtype (qq9 i) → qq2 (qq8.run i)) (fun g => ∀ (i : Obj.El
                                                     (ISub q)), ival i = ieval g i) (fun i g => ∀ (i_1 : Subtype (qq9 i)), i_1.val = g i_1) qq16 qq41 :); have qq45 := (fun (qq43 : ShelfModel.Sample) => @AutoInt.solve (Subtype (qq9 qq43))
                                                     (qq2 (qq8.run qq43)) Subtype.val :); (Transfer.doneBase qq8.stage _ (Transfer.finish _ _ qq42 qq45) :) :); (Transfer.discharge _ _ (IPred I) _ _ qq7 qq47 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u + 1)) (Type u)) qq48 :)
                                                   exact AutoInt.of_spec (Transfer.doneClose _ _ qq50))) h
  · have h : ∀ a : ISub (otherSide q), ¬p (ival a) :=
      fun a => mt (hq _).mp (mem_other.mp (ival_mem a))
    simpa only [dif_neg (h _)] using r _ ival (by (set_option backward.isDefEq.respectTransparency false in
                                                   let qq4 := GermKit.U.standard (Type u)
                                                   let qq13 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) qq4 Transfer.Prog.empty I
                                                   let qq16 := ISub (otherSide q)
                                                   let qq21 := Arr qq16 I
                                                   have qq56 := fun (qq1 : ShelfModel.Stage) => have qq54 := (fun (qq2 : ShelfModel.Sample → Type u) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type u) qq4 _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq5
                                                     (@Transfer.tr_std qq1 Type Prop) :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq6 :); have qq53 := (fun (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2
                                                     (qq8.run i) → Prop) (qq10 : Rep qq8.stage q qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run i))
                                                     (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _
                                                     (@Transfer.Prog.models_push _ _ _ _ _ q _ qq9 qq11 qq10) :); have qq14 := (@Transfer.Prog.models_push qq8.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq13
                                                     (otherSide q) (fun i => ⟨PUnit.unit, qq2 (qq8.run i)⟩) (fun i i_1 => ¬qq9 i i_1) qq11 qq12 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq14 :);
                                                     have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ qq16 _ (fun i => { i_1 // ¬qq9 i i_1 }) (@Transfer.Prog.models_empty qq8.stage) qq15 :);
                                                     have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run i)) qq17 (Rep.reidx qq3 qq8) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     ρ.1.2 → ρ.2) _ _ qq18 :); have qq47 := (fun (qq20 : Obj.El qq21) (qq22 : Reidx qq8.stage) (qq23 : (i : ShelfModel.Sample) → { i_1 // ¬qq9 (qq22.run i) i_1 } → qq2 (qq8.run (qq22.run i)))
                                                     (qq24 : Rep qq22.stage qq20 qq23) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage)
                                                     (Rep.reidx (Rep.reidx qq3 qq8) qq22) :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _ (@Transfer.Prog.models_push _ _ _ _ qq13 q _ _ qq25
                                                     (@Rep.reidx _ _ _ q qq9 qq10 qq22)) :); have qq27 := (@Transfer.Prog.models_push qq22.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq13 (otherSide q) (fun i =>
                                                     ⟨PUnit.unit, qq2 (qq8.run (qq22.run i))⟩) (fun i i_1 => ¬qq9 (qq22.run i) i_1) qq25 qq26 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq27 :);
                                                     have qq45 := (fun (qq29 : Obj.El qq16) (qq30 : Reidx qq22.stage) (qq31 : (i : ShelfModel.Sample) → { i_1 // ¬qq9 (qq22.run (qq30.run i)) i_1 }) (qq32 : Rep qq30.stage qq29 qq31) =>
                                                     have qq33 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq8) qq22) qq30 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run (qq22.run
                                                     (qq30.run i)))) (@Transfer.Prog.models_empty qq30.stage) qq33 :); have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _
                                                     (@Transfer.Prog.models_push _ _ _ _ qq13 q _ _ qq34 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq9 qq10 qq22) qq30)) :); have qq36 := (@Transfer.Prog.models_push qq30.stage
                                                     ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq13 (otherSide q) (fun i => ⟨PUnit.unit, qq2 (qq8.run (qq22.run (qq30.run i)))⟩) (fun i i_1 => ¬qq9 (qq22.run
                                                     (qq30.run i)) i_1) qq34 qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) qq16 _ qq29 _ qq31 qq36 qq32 :); have qq38 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@ival._proof_1 I (otherSide q) qq29) _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ qq16 _ (fun i => { i_1 // ¬qq9 (qq22.run (qq30.run i)) i_1 })
                                                     (@Transfer.Prog.models_empty qq30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq36) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq8.run
                                                     (qq22.run (qq30.run i)))) qq39 qq33 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq21 _ qq20 _ (fun i => qq23 (qq30.run i)) qq40 (Rep.reidx qq24 qq30) :);
                                                     have qq42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq16 _ qq29 _ qq31 qq41 qq32 :); have qq43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq16 I qq20 qq29) _ qq42 :);
                                                     (Transfer.tr_eq _ _ (ival qq29) (ieval qq20 qq29) _ _ qq38 qq43 :) :); (@Transfer.tr_all qq22.stage qq16 (fun i => { i_1 // ¬qq9 (qq22.run i) i_1 }) (fun i => ival i = ieval qq20 i)
                                                     (fun i i_1 => i_1.val = qq23 i i_1) qq28 qq45 :) :); have qq48 := (@Transfer.tr_ex qq8.stage qq21 (fun i => { i_1 // ¬qq9 i i_1 } → qq2 (qq8.run i)) (fun g =>
                                                     ∀ (i : Obj.El qq16), ival i = ieval g i) (fun i g => ∀ (i_1 : { i_1 // ¬qq9 i i_1 }), i_1.val = g i_1) qq19 qq47 :); have qq51 := (fun (qq49 : ShelfModel.Sample) => @AutoInt.solve
                                                     ({ i // ¬qq9 qq49 i }) (qq2 (qq8.run qq49)) Subtype.val :); (Transfer.doneBase qq8.stage _ (Transfer.finish _ _ qq48 qq51) :) :); (Transfer.discharge _ _ (IPred I) _ _ qq7 qq53 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u + 1)) (Type u)) qq54 :)
                                                   exact AutoInt.of_spec (Transfer.doneClose _ _ qq56))) h

theorem DifRule.ifRule (rule : DifRule α P)
    (pull : ∀ {x}, P I (fun i => i) x →
      ∀ (J : Obj.{u}) (r : J → I), IsInternal r → P J r (fun j => x (r j))) :
    IfRule α (P I (fun i => i)) := by
  intro p _ x y hp hx hy
  exact rule p (fun i _ => x i) (fun i _ => y i) hp
    (fun _ _ h _ => pull hx _ _ h) (fun _ _ h _ => pull hy _ _ h)

end

/-- For nondependent data, upgrade ite + pullback rules to splitting:
if both pieces nonempty, use retractions. -/
theorem split_of_ifRule {I : Obj.{u}} {α : Sort v}
    (P : ∀ J : Obj.{u}, (J → α) → Prop)
    (hi : IfRule (fun _ => α) (P I))
    (pull : ∀ {J x}, P J x → ∀ r : I ⟶ᵢ J, P I (fun i => x (r i)))
    (q : IPred I) {x : I → α}
    (l : P (ISub q) (fun a => x (ival a))) (r : P (ISub (otherSide q)) (fun a => x (ival a))) :
    P I x := by
  classical
  have full {p : IPred I} (h : P (ISub p) (fun a => x (ival a))) (e : ∀ i, i ∈ p) :
      P I x := by
    obtain ⟨r,er⟩ : ∃ r : I ⟶ᵢ ISub p, ∀ i, ival (r i) = i := by
      (suffices qqq0 : ∀ {I : Type u} {p : I → Prop}, (∀ (i : I), p i) → ∃ (r : I → Subtype p), ∀ (i : I), (r i).val = i from (by
          set_option backward.isDefEq.respectTransparency false in
          have qq58 := fun (qq1 : ShelfModel.Stage) => have qq56 := (fun (qq2 : ShelfModel.Sample → Type u) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ qq2
            (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :);
            have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq55 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop) (qq9 : Rep qq7.stage p qq8) => have qq21 := (fun
            (qq10 : Obj.El I) (qq11 : Reidx qq7.stage) (qq12 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq11.run i))) (qq13 : Rep qq11.stage qq10 qq12) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
            (Type u)) _ I _ (fun i => qq2 (qq7.run (qq11.run i))) (@Transfer.Prog.models_empty qq11.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq11) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
            (fixed Prop) _ (fun i => Prop) qq14 (@Transfer.tr_std qq11.stage Type Prop) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => qq8 (qq11.run i)) qq15
            (Rep.reidx qq9 qq11) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq10 _ qq12 qq16 qq13 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) p qq10) _ qq17 :);
            have qq19 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p qq10) _ (fun i => qq8 (qq11.run i) (qq12 i)) (@Transfer.Prog.models_empty qq11.stage) qq18 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2) _ _ qq19 :) :); have qq22 := (Transfer.tr_all _ _ (fun i => i ∈ p) _ (Rep.reidx qq3 qq7) qq21 :); have qq54 := (fun (qq23 : Reidx qq7.stage) (qq24 : ∀ (i : ShelfModel.Sample) (i_1 : qq2 (qq7.run (qq23.run i))), qq8
            (qq23.run i) i_1) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq7.run (qq23.run i))) (@Transfer.Prog.models_empty qq23.stage) (Rep.reidx
            (Rep.reidx qq3 qq7) qq23) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub p) _ (fun i => Subtype (qq8 (qq23.run i))) qq25 (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq25 (@Rep.reidx _ _ _ p qq8 qq9 qq23))) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq26 :); have qq49 := (fun (qq28 : Obj.El (Arr I (ISub p)))
            (qq29 : Reidx qq23.stage) (qq30 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq23.run (qq29.run i))) → Subtype (qq8 (qq23.run (qq29.run i)))) (qq31 : Rep qq29.stage qq28 qq30) => have qq32 := (Rep.reidx (Rep.reidx
            (Rep.reidx qq3 qq7) qq23) qq29 :); have qq47 := (fun (qq33 : Obj.El I) (qq34 : Reidx qq29.stage) (qq35 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq23.run (qq29.run (qq34.run i))))) (qq36 : Rep qq34.stage qq33 qq35) =>
            have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => qq2 (qq7.run (qq23.run (qq29.run (qq34.run i))))) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx qq32 qq34) :);
            have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq9 qq23) qq29) qq34 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => qq8 (qq23.run (qq29.run (qq34.run i)))) qq37 qq38 :);
            have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub p) _ (fun i => Subtype (qq8 (qq23.run (qq29.run (qq34.run i))))) qq37 (@Transfer.Prog.rep_readType _ _ _ _ _ qq39) :);
            have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (ISub p)) _ qq28 _ (fun i => qq30 (qq34.run i)) qq40 (Rep.reidx qq31 qq34) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) I _ qq33 _ qq35 qq41 qq36 :); have qq43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (ISub p) qq28 qq33) _ qq42 :); have qq44 := (@Transfer.Prog.models_push qq34.stage
            ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
            (Type u)) Transfer.Prog.empty I) p) (ieval qq28 qq33) (fun i => ⟨⟨PUnit.unit, qq2 (qq7.run (qq23.run (qq29.run (qq34.run i))))⟩, qq8 (qq23.run (qq29.run (qq34.run i)))⟩) (fun i => qq30 (qq34.run i) (qq35 i)) qq39 qq43 :);
            have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p (ieval qq28 qq33)) _ qq44 :); (Transfer.tr_eq _ _ (ival (ieval qq28 qq33)) _ _ _ qq45 qq36 :) :); (@Transfer.tr_all qq29.stage I (fun i => qq2 (qq7.run (qq23.run
            (qq29.run i)))) (fun i => ival (ieval qq28 i) = i) (fun i i_1 => (qq30 i i_1).val = i_1) qq32 qq47 :) :); have qq50 := (@Transfer.tr_ex qq23.stage (Arr I (ISub p)) (fun i => qq2 (qq7.run (qq23.run i)) → Subtype (qq8
            (qq23.run i))) (fun r => ∀ (i : Obj.El I), ival (ieval r i) = i) (fun i r => ∀ (i_1 : qq2 (qq7.run (qq23.run i))), (r i_1).val = i_1) qq27 qq49 :); have qq52 := (fun (qq51 : ShelfModel.Sample) => qqq0 (qq24 qq51) :);
            (Transfer.doneBase qq23.stage _ (Transfer.finish _ _ qq50 qq52) :) :); (Transfer.dischargeProof _ _ _ e _ qq22 qq54 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq55 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u + 1)) (Type u)) qq56 :)
          exact Transfer.doneClose _ _ qq58); clear I hi pull q x l r p h e; intro I p e); exact ⟨fun i => ⟨i,e i⟩,fun _ => rfl⟩
    simpa only [er] using pull h r
  by_cases h : ∀ i, i ∈ q
  · exact full l h
  by_cases g : ∀ i, i ∈ otherSide q
  · exact full r g
  obtain ⟨a,b,ha,hb⟩ :
      ∃ a : I ⟶ᵢ ISub q, ∃ b : I ⟶ᵢ ISub (otherSide q),
        (∀ i, i ∈ q → ival (a i) = i) ∧ (∀ i, i ∉ q → ival (b i) = i) := by
    (suffices qqq0 : ∀ {I : Type u} (q : I → Prop), (¬∀ (i : I), q i) → (¬∀ (i : I), (fun (i : I) => ¬q i) i) → ∃ (a : I → Subtype q) (b : I → { i : I // ¬q i }), (∀ (i : I), q i → (a i).val = i) ∧ ∀ (i : I), ¬q i → (b i).val = i from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := GermKit.U.standard (Type u)
        let qq6 := fixed Prop
        let qq18 := Arr I qq6
        let qq32 := otherSide q
        let qq37 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) qq4 Transfer.Prog.empty I
        let qq61 := ISub qq32
        let qq65 := Arr I qq61
        have qq129 := fun (qq1 : ShelfModel.Stage) => have qq127 := (fun (qq2 : ShelfModel.Sample → Type u) (qq3 : Rep qq1 I qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq5 (@Transfer.tr_std qq1 Type Prop) :);
          have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq126 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → Prop) (qq11 : Rep qq9.stage q qq10) => have qq24 := (fun
          (qq12 : Obj.El I) (qq13 : Reidx qq9.stage) (qq14 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq13.run i))) (qq15 : Rep qq13.stage qq12 qq14) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2
          (qq9.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq13) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq16
          (@Transfer.tr_std qq13.stage Type Prop) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq18 _ q _ (fun i => qq10 (qq13.run i)) qq17 (Rep.reidx qq11 qq13) :); have qq20 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) I _ qq12 _ qq14 qq19 qq15 :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 q qq12) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval q qq12) _ (fun i =>
          qq10 (qq13.run i) (qq14 i)) (@Transfer.Prog.models_empty qq13.stage) qq21 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq22 :) :); have qq25 := (Transfer.tr_all _ _ (fun i => i ∈ q) _ (Rep.reidx qq3 qq9) qq24 :);
          have qq124 := (fun (qq26 : Reidx qq9.stage) (qq27 : ∀ (i : ShelfModel.Sample), ¬∀ (i_1 : qq2 (qq9.run (qq26.run i))), qq10 (qq26.run i) i_1) => have qq43 := (fun (qq28 : Obj.El I) (qq29 : Reidx qq26.stage)
          (qq30 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq26.run (qq29.run i)))) (qq31 : Rep qq29.stage qq28 qq30) => have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _ (@Transfer.Prog.models_empty qq29.stage) (@Rep.reidx _ qq4 _ I _ (Rep.reidx (Rep.reidx qq3 qq9) qq26) qq29)) (@Rep.reidx _ _ _ q _
          (@Rep.reidx _ _ _ q qq10 qq11 qq26) qq29)) :); have qq34 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq26) qq29 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq9.run (qq26.run
          (qq29.run i)))) (@Transfer.Prog.models_empty qq29.stage) qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq35 (@Transfer.tr_std qq29.stage Type Prop) :);
          have qq38 := (@Transfer.Prog.models_push qq29.stage ((_ : (_ : PUnit.{1}) × Type u) × Type) (fun ρ => ρ.1.2 → ρ.2) qq18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type) (GermKit.U.standard Type) qq37 qq6) qq32
          (fun i => ⟨⟨PUnit.unit, qq2 (qq9.run (qq26.run (qq29.run i)))⟩, Prop⟩) (fun i i_1 => ¬qq10 (qq26.run (qq29.run i)) i_1) qq36 qq33 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq28 _ qq30 qq38 qq31 :);
          have qq40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 qq32 qq28) _ qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval qq32 qq28) _ (fun i => ¬qq10 (qq26.run (qq29.run i)) (qq30 i))
          (@Transfer.Prog.models_empty qq29.stage) qq40 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq41 :) :); have qq44 := (@Transfer.tr_all qq26.stage I (fun i => qq2 (qq9.run (qq26.run i))) (fun i => i ∈ qq32) (fun i i_1 =>
          ¬qq10 (qq26.run i) i_1) (Rep.reidx (Rep.reidx qq3 qq9) qq26) qq43 :); have qq122 := (fun (qq45 : Reidx qq26.stage) (qq46 : ∀ (i : ShelfModel.Sample), ¬∀ (i_1 : qq2 (qq9.run (qq26.run (qq45.run i)))), ¬qq10 (qq26.run
          (qq45.run i)) i_1) => have qq47 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq26) qq45 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq9.run (qq26.run (qq45.run i))))
          (@Transfer.Prog.models_empty qq45.stage) qq47 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq10 (qq26.run (qq45.run i))) qq48 (Rep.reidx (Rep.reidx qq11 qq26) qq45) :);
          have qq50 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ (ISub q) _ (fun i => Subtype (qq10 (qq26.run (qq45.run i)))) qq48 qq50 :);
          have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq51 :); have qq117 := (fun (qq53 : Obj.El (Arr I (ISub q))) (qq54 : Reidx qq45.stage) (qq55 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq26.run (qq45.run
          (qq54.run i)))) → Subtype (qq10 (qq26.run (qq45.run (qq54.run i))))) (qq56 : Rep qq54.stage qq53 qq55) => have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _ (@Transfer.Prog.models_push _ _ _ _ qq37 q _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ qq4 _ I _ qq47 qq54)) (@Rep.reidx _ _ _ q _ (Rep.reidx (Rep.reidx qq11 qq26) qq45) qq54)) :);
          have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq9.run (qq26.run (qq45.run (qq54.run i))))) (@Transfer.Prog.models_empty qq54.stage) (Rep.reidx qq47 qq54) :);
          have qq59 := (@Transfer.Prog.models_push qq54.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq37 qq32 (fun i => ⟨PUnit.unit, qq2 (qq9.run (qq26.run (qq45.run (qq54.run i))))⟩) (fun i i_1 => ¬qq10 (qq26.run
          (qq45.run (qq54.run i))) i_1) qq58 qq57 :); have qq60 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq59 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ qq61 _ (fun i =>
          { i_1 // ¬qq10 (qq26.run (qq45.run (qq54.run i))) i_1 }) qq58 qq60 :); have qq63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq62 :); have qq115 := (fun (qq64 : Obj.El qq65) (qq66 : Reidx qq54.stage)
          (qq67 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run i))))) → { i_1 // ¬qq10 (qq26.run (qq45.run (qq54.run (qq66.run i)))) i_1 }) (qq68 : Rep qq66.stage qq64 qq67) => have qq89 := (fun
          (qq69 : Obj.El I) (qq70 : Reidx qq66.stage) (qq71 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i))))))) (qq72 : Rep qq70.stage qq69 qq71) => have qq73 := (Transfer.Prog.models_push _
          (fun ρ => Type u) qq4 _ I _ (fun i => qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i))))))) (@Transfer.Prog.models_empty qq70.stage) (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _
          (Rep.reidx qq47 qq54) qq66) qq70) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq73 (@Transfer.tr_std qq70.stage Type Prop) :);
          have qq75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq18 _ q _ (fun i => qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i)))))) qq74 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (Rep.reidx
          (Rep.reidx qq11 qq26) qq45) qq54) qq66) qq70) :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq69 _ qq71 qq75 qq72 :); have qq77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 q qq69) _ qq76 :);
          have qq78 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq6 _ (ieval q qq69) _ (fun i => qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i))))) (qq71 i)) (@Transfer.Prog.models_empty qq70.stage) qq77 :);
          have qq79 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i)))))) qq73
          (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (Rep.reidx (Rep.reidx qq11 qq26) qq45) qq54) qq66) qq70) :); have qq81 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ (ISub q) _ (fun i => Subtype (qq10
          (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i))))))) qq73 (@Transfer.Prog.rep_readType _ _ _ _ _ qq80) :); have qq82 := (Rep.reidx (@Rep.reidx _ _ _ qq53 qq55 qq56 qq66) qq70 :); have qq83 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) (Arr I (ISub q)) _ qq53 _ (fun i => qq55 (qq66.run (qq70.run i))) qq81 qq82 :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq69 _ qq71 qq83 qq72 :);
          have qq85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (ISub q) qq53 qq69) _ qq84 :); have qq86 := (@Transfer.Prog.models_push qq70.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub q)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq37 q) (ieval qq53 qq69) (fun i => ⟨⟨PUnit.unit, qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq70.run i))))))⟩, qq10 (qq26.run (qq45.run
          (qq54.run (qq66.run (qq70.run i)))))⟩) (fun i => qq55 (qq66.run (qq70.run i)) (qq71 i)) qq80 qq85 :); have qq87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q (ieval qq53 qq69)) _ qq86 :);
          have qq88 := (Transfer.tr_eq _ _ (ival (ieval qq53 qq69)) _ _ _ qq87 qq72 :); (Transfer.tr_arrow (qq69 ∈ q) _ _ _ qq79 qq88 :) :); have qq90 := (Transfer.tr_all _ _ (fun i => i ∈ q → ival (ieval qq53 i) = i) (fun i i_1 => qq10
          (qq26.run (qq45.run (qq54.run (qq66.run i)))) i_1 → (qq55 (qq66.run i) i_1).val = i_1) (@Rep.reidx _ qq4 _ I _ (Rep.reidx qq47 qq54) qq66) qq89 :); have qq113 := (fun (qq91 : Obj.El I) (qq92 : Reidx qq66.stage)
          (qq93 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))))) (qq94 : Rep qq92.stage qq91 qq93) => have qq95 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ I _ (fun i => qq2
          (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))))) (@Transfer.Prog.models_empty qq92.stage) (@Rep.reidx _ qq4 _ I _ (@Rep.reidx _ qq4 _ I _ (Rep.reidx qq47 qq54) qq66) qq92) :);
          have qq96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq6 _ (fun i => Prop) qq95 (@Transfer.tr_std qq92.stage Type Prop) :); have qq97 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) qq18 _ q _ (fun i => qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i)))))) qq96 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _ (Rep.reidx (Rep.reidx qq11 qq26) qq45) qq54) qq66) qq92) :);
          have qq98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq91 _ qq93 qq97 qq94 :); have qq99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq6 q qq91) _ qq98 :); have qq100 := (Transfer.Prog.models_push _
          (fun ρ => Prop) qq6 _ (ieval q qq91) _ (fun i => qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))) (qq93 i)) (@Transfer.Prog.models_empty qq92.stage) qq99 :); have qq101 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ qq100 :); have qq102 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i)))))) qq95 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q _
          (@Rep.reidx _ _ _ q _ (Rep.reidx (Rep.reidx qq11 qq26) qq45) qq54) qq66) qq92) :); have qq103 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _ qq102 :); have qq104 := (@Transfer.Prog.models_push qq92.stage
          ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq37 qq32 (fun i => ⟨PUnit.unit, qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))))⟩) (fun i i_1 => ¬qq10 (qq26.run (qq45.run (qq54.run (qq66.run
          (qq92.run i))))) i_1) qq95 qq103 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ => Type u) qq4 _ qq61 _ (fun i => { i_1 // ¬qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))) i_1 }) qq95
          (@Transfer.Prog.rep_readType _ _ _ _ _ qq104) :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq65 _ qq64 _ (fun i => qq67 (qq92.run i)) qq105 (Rep.reidx qq68 qq92) :);
          have qq107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq91 _ qq93 qq106 qq94 :); have qq108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qq61 qq64 qq91) _ qq107 :);
          have qq109 := (@Transfer.Prog.models_push qq92.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) qq61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) qq37 qq32)
          (ieval qq64 qq91) (fun i => ⟨⟨PUnit.unit, qq2 (qq9.run (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))))⟩, fun i_1 => ¬qq10 (qq26.run (qq45.run (qq54.run (qq66.run (qq92.run i))))) i_1⟩) (fun i => qq67 (qq92.run i)
          (qq93 i)) qq104 qq108 :); have qq110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I qq32 (ieval qq64 qq91)) _ qq109 :); have qq111 := (Transfer.tr_eq _ _ (ival (ieval qq64 qq91)) _ _ _ qq110 qq94 :);
          (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (qq91 ∈ q) _ qq101) qq111 :) :); have qq114 := (Transfer.tr_all _ _ (fun i => i ∉ q → ival (ieval qq64 i) = i) (fun i i_1 => ¬qq10 (qq26.run (qq45.run (qq54.run
          (qq66.run i)))) i_1 → (qq67 i i_1).val = i_1) (@Rep.reidx _ qq4 _ I _ (Rep.reidx qq47 qq54) qq66) qq113 :); (Transfer.tr_and _ _ _ _ qq90 qq114 :) :); (@Transfer.tr_ex qq54.stage qq65 (fun i => qq2 (qq9.run (qq26.run (qq45.run
          (qq54.run i)))) → { i_1 // ¬qq10 (qq26.run (qq45.run (qq54.run i))) i_1 }) (fun b => (∀ i ∈ q, ival (ieval qq53 i) = i) ∧ ∀ i ∉ q, ival (ieval b i) = i) (fun i b => (∀ (i_1 : qq2 (qq9.run (qq26.run (qq45.run (qq54.run i))))), qq10
          (qq26.run (qq45.run (qq54.run i))) i_1 → (qq55 i i_1).val = i_1) ∧ ∀ (i_1 : qq2 (qq9.run (qq26.run (qq45.run (qq54.run i))))), ¬qq10 (qq26.run (qq45.run (qq54.run i))) i_1 → (b i_1).val = i_1) qq63 qq115 :) :);
          have qq118 := (@Transfer.tr_ex qq45.stage (Arr I (ISub q)) (fun i => qq2 (qq9.run (qq26.run (qq45.run i))) → Subtype (qq10 (qq26.run (qq45.run i)))) (fun (a : Obj.El (Arr I (ISub q))) => ∃ (b : Obj.El qq65), (∀ i ∈ q, ival
          (ieval a i) = i) ∧ ∀ i ∉ q, ival (ieval b i) = i) (fun (i : ShelfModel.Sample) (a : qq2 (qq9.run (qq26.run (qq45.run i))) → Subtype (qq10 (qq26.run (qq45.run i)))) => ∃ (b : qq2 (qq9.run (qq26.run
          (qq45.run i))) → { i_1 : qq2 (qq9.run (qq26.run (qq45.run i))) // ¬qq10 (qq26.run (qq45.run i)) i_1 }), (∀ (i_1 : qq2 (qq9.run (qq26.run (qq45.run i)))), qq10 (qq26.run (qq45.run i)) i_1 → (a i_1).val = i_1) ∧ ∀ (i_1 : qq2
          (qq9.run (qq26.run (qq45.run i)))), ¬qq10 (qq26.run (qq45.run i)) i_1 → (b i_1).val = i_1) qq52 qq117 :); have qq120 := (fun (qq119 : ShelfModel.Sample) => qqq0 _ (qq27 (qq45.run qq119)) (qq46 qq119) :);
          (Transfer.doneBase qq45.stage _ (Transfer.finish _ _ qq118 qq120) :) :); (Transfer.dischargeProof _ _ _ g _ (Transfer.tr_not _ _ qq44) qq122 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ qq25) qq124 :) :);
          (Transfer.discharge _ _ (IPred I) _ _ qq8 qq126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u + 1)) (Type u)) qq127 :)
        exact Transfer.doneClose _ _ qq129); clear I hi pull q x l r full h g; intro I q h g)
    classical
    push Not at h g
    obtain ⟨j,hj⟩ := g
    obtain ⟨k,hk⟩ := h
    refine ⟨fun i => if hi : q i then ⟨i,hi⟩ else ⟨j,hj⟩,
      fun i => if hi : q i then ⟨k,hk⟩ else ⟨i,hi⟩,?_,?_⟩
    · intro i e; simp [e]
    · intro i e; simp [e]
  have eq : (fun i => if i ∈ q then x (ival (a i)) else x (ival (b i))) = x := by
    funext i; split
    · exact congrArg x (ha i ‹_›)
    · exact congrArg x (hb i ‹_›)
  exact eq ▸ hi (fun i => i ∈ q) _ _ ⟨q, fun _ => .rfl⟩ (pull l a) (pull r b)

end RichRules

open RichRules
universe u v
variable {I : Obj} {G : Scale}

theorem Reward.split (q : IPred I) {x : I → G.R}
    (l : Reward (fun a : ISub q => x (ival a)))
    (r : Reward (fun a : ISub (otherSide q) => x (ival a))) : Reward x :=
  split_of_ifRule (fun _ => Reward)
    (fun _ _ _ _ hp ha hb => Reward.ite ha hb hp)
    (fun h r => Reward.pull (hu := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qqi1 _
                            have qq47 := fun (qq1 : ShelfModel.Stage) => have qq45 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                              (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq43 := (fun (qq4 : ShelfModel.Sample → Type u_1) (qq5 : Rep qq1 qqi1 qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                              (GermKit.U.standard (Type u_1)) _ qqi1 _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq42 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2
                              (qq9.run i) → qq4 (qq9.run i)) (qq11 : Rep qq9.stage r qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run i))
                              (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ qqi1 _ (fun i => qq4 (qq9.run i)) qq12
                              (Rep.reidx qq5 qq9) :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq36 := (fun (qq15 : Obj.El (Arr I qqi1)) (qq16 : Reidx qq9.stage)
                              (qq17 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run i)) → qq4 (qq9.run (qq16.run i))) (qq18 : Rep qq16.stage qq15 qq17) => have qq34 := (fun (qq19 : Obj.El I) (qq20 : Reidx qq16.stage)
                              (qq21 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run (qq20.run i)))) (qq22 : Rep qq20.stage qq19 qq21) => have qq23 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq16) qq20 :);
                              have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq16.run (qq20.run i)))) (@Transfer.Prog.models_empty qq20.stage) qq23 :);
                              have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq9) qq16) qq20 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ qqi1 _ (fun i => qq4 (qq9.run (qq16.run
                              (qq20.run i)))) qq24 qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qqi1) _ r _ (fun i => qq10 (qq16.run (qq20.run i))) qq26 (Rep.reidx (Rep.reidx qq11 qq16) qq20) :);
                              have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq19 _ qq21 qq27 qq22 :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qqi1 r qq19) _ qq28 :);
                              have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qqi1) _ qq15 _ (fun i => qq17 (qq20.run i)) qq26 (@Rep.reidx _ _ _ qq15 qq17 qq18 qq20) :); have qq31 := (Transfer.Prog.models_push _
                              (fun ρ => ρ.1.1.2) I _ qq19 _ qq21 qq30 qq22 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qqi1 qq15 qq19) _ qq31 :); (Transfer.tr_eq _ _ (ieval r qq19)
                              (ieval qq15 qq19) _ _ qq29 qq32 :) :); (Transfer.tr_all _ _ (fun i => ieval r i = ieval qq15 i) (fun i i_1 => qq10 (qq16.run i) i_1 = qq17 i i_1) (Rep.reidx (Rep.reidx qq3 qq9) qq16) qq34 :) :);
                              have qq37 := (@Transfer.tr_ex qq9.stage (Arr I qqi1) (fun i => qq2 (qq9.run i) → qq4 (qq9.run i)) (fun g => ∀ (i : Obj.El I), ieval r i = ieval g i) (fun i g => ∀ (i_1 : qq2
                              (qq9.run i)), qq10 i i_1 = g i_1) qq14 qq36 :); have qq40 := (fun (qq38 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq9.run qq38)) (qq4 (qq9.run qq38)) (qq10 qq38) :); (Transfer.doneBase qq9.stage _
                              (Transfer.finish _ _ qq37 qq40) :) :); (Transfer.discharge _ _ (Arr I qqi1) _ _ qq8 qq42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq43 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq45 :)
                            exact AutoInt.of_spec (Transfer.doneClose _ _ qq47))) h r) q l r

theorem Global.split (q : IPred I) {x : I → G.R}
    (l : Global (fun a : ISub q => x (ival a)))
    (r : Global (fun a : ISub (otherSide q) => x (ival a))) : Global x :=
  split_of_ifRule (fun _ => Global)
    (fun _ _ _ _ hp ha hb => Global.ite ha hb hp)
    (fun h r => Global.pull (hu := by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qqi1 _
                            have qq47 := fun (qq1 : ShelfModel.Stage) => have qq45 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                              (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq43 := (fun (qq4 : ShelfModel.Sample → Type u_1) (qq5 : Rep qq1 qqi1 qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                              (GermKit.U.standard (Type u_1)) _ qqi1 _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq42 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq2
                              (qq9.run i) → qq4 (qq9.run i)) (qq11 : Rep qq9.stage r qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run i))
                              (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ qqi1 _ (fun i => qq4 (qq9.run i)) qq12
                              (Rep.reidx qq5 qq9) :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq36 := (fun (qq15 : Obj.El (Arr I qqi1)) (qq16 : Reidx qq9.stage)
                              (qq17 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run i)) → qq4 (qq9.run (qq16.run i))) (qq18 : Rep qq16.stage qq15 qq17) => have qq34 := (fun (qq19 : Obj.El I) (qq20 : Reidx qq16.stage)
                              (qq21 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq16.run (qq20.run i)))) (qq22 : Rep qq20.stage qq19 qq21) => have qq23 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq16) qq20 :);
                              have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq9.run (qq16.run (qq20.run i)))) (@Transfer.Prog.models_empty qq20.stage) qq23 :);
                              have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq9) qq16) qq20 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ qqi1 _ (fun i => qq4 (qq9.run (qq16.run
                              (qq20.run i)))) qq24 qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qqi1) _ r _ (fun i => qq10 (qq16.run (qq20.run i))) qq26 (Rep.reidx (Rep.reidx qq11 qq16) qq20) :);
                              have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq19 _ qq21 qq27 qq22 :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qqi1 r qq19) _ qq28 :);
                              have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I qqi1) _ qq15 _ (fun i => qq17 (qq20.run i)) qq26 (@Rep.reidx _ _ _ qq15 qq17 qq18 qq20) :); have qq31 := (Transfer.Prog.models_push _
                              (fun ρ => ρ.1.1.2) I _ qq19 _ qq21 qq30 qq22 :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I qqi1 qq15 qq19) _ qq31 :); (Transfer.tr_eq _ _ (ieval r qq19)
                              (ieval qq15 qq19) _ _ qq29 qq32 :) :); (Transfer.tr_all _ _ (fun i => ieval r i = ieval qq15 i) (fun i i_1 => qq10 (qq16.run i) i_1 = qq17 i i_1) (Rep.reidx (Rep.reidx qq3 qq9) qq16) qq34 :) :);
                              have qq37 := (@Transfer.tr_ex qq9.stage (Arr I qqi1) (fun i => qq2 (qq9.run i) → qq4 (qq9.run i)) (fun g => ∀ (i : Obj.El I), ieval r i = ieval g i) (fun i g => ∀ (i_1 : qq2
                              (qq9.run i)), qq10 i i_1 = g i_1) qq14 qq36 :); have qq40 := (fun (qq38 : ShelfModel.Sample) => @AutoInt.solve (qq2 (qq9.run qq38)) (qq4 (qq9.run qq38)) (qq10 qq38) :); (Transfer.doneBase qq9.stage _
                              (Transfer.finish _ _ qq37 qq40) :) :); (Transfer.discharge _ _ (Arr I qqi1) _ _ qq8 qq42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq43 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq45 :)
                            exact AutoInt.of_spec (Transfer.doneClose _ _ qq47))) h r) q l r

theorem Penalty.split (q : IPred I) {x : I → G.R}
    (l : Penalty (fun a : ISub q => x (ival a)))
    (r : Penalty (fun a : ISub (otherSide q) => x (ival a))) : Penalty x :=
  Reward.split q l r

theorem TwoWay.split (q : IPred I) {x : I → G.R}
    (l : TwoWay (fun a : ISub q => x (ival a)))
    (r : TwoWay (fun a : ISub (otherSide q) => x (ival a))) : TwoWay x :=
  ⟨.split q l.1 r.1,.split q l.2 r.2⟩

theorem Knotted.split {α : I → Sort u} (q : IPred I) {x : ∀ i, α i}
    (l : Knotted (fun a : ISub q => x (ival a)))
    (r : Knotted (fun a : ISub (otherSide q) => x (ival a))) : Knotted x :=
  OnKernel.split q l r

theorem IsInternal.split {M : Obj} (q : IPred I) {x : I → M}
    (l : IsInternal (fun a : ISub q => x (ival a)))
    (r : IsInternal (fun a : ISub (otherSide q) => x (ival a))) : IsInternal x := by
  refine split_of_ifRule (fun _ => IsInternal) ?_
    (fun h r => IsInternal.comp h (isInternal_arr r)) q l r
  rintro p _ _ _ ⟨p',hp⟩ ⟨a,rfl⟩ ⟨b,rfl⟩
  classical
  simpa only [hp] using
    show IsInternal (fun i => if i ∈ p' then a i else b i) from (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let qq18 := Arr I M
                                                                     have qq81 := fun (qq1 : ShelfModel.Stage) => have qq79 := (fun (qq2 : ShelfModel.Sample → Type u_2) (qq3 : Rep qq1 I qq2) => have qq6 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                       (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq6 (@Transfer.tr_std qq1 Type Prop) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                       ρ.1.2 → ρ.2) _ _ qq7 :); have qq77 := (fun (qq4 : ShelfModel.Sample → Type u_1) (qq5 : Rep qq1 M qq4) => have qq76 := (fun (qq9 : Reidx qq1)
                                                                       (qq10 : (i : ShelfModel.Sample) → qq2 (qq9.run i) → Prop) (qq11 : Rep qq9.stage p' qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                                       (GermKit.U.standard (Type u_2)) _ I _ (fun i => qq2 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :);
                                                                       have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ M _ (fun i => qq4 (qq9.run i)) qq12 (Rep.reidx qq5 qq9) :);
                                                                       have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq13 :); have qq75 := (fun (qq15 : Reidx qq9.stage) (qq16 : (i : ShelfModel.Sample) → qq2 (qq9.run
                                                                       (qq15.run i)) → qq4 (qq9.run (qq15.run i))) (qq17 : Rep qq15.stage a qq16) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                                       (Type u_2)) _ I _ (fun i => qq2 (qq9.run (qq15.run i))) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq15) :);
                                                                       have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ M _ (fun i => qq4 (qq9.run (qq15.run i))) qq19 (Rep.reidx
                                                                       (Rep.reidx qq5 qq9) qq15) :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq20 :); have qq74 := (fun (qq22 : Reidx qq15.stage)
                                                                       (qq23 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq15.run (qq22.run i))) → qq4 (qq9.run (qq15.run (qq22.run i)))) (qq24 : Rep qq22.stage b qq23) =>
                                                                       have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq9) qq15) qq22 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _
                                                                       (fun i => qq2 (qq9.run (qq15.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq25 :); have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq9) qq15) qq22 :);
                                                                       have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ M _ (fun i => qq4 (qq9.run (qq15.run (qq22.run i)))) qq26 qq27 :);
                                                                       have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq28 :); have qq68 := (fun (qq30 : Obj.El qq18) (qq31 : Reidx qq22.stage)
                                                                       (qq32 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq15.run (qq22.run (qq31.run i)))) → qq4 (qq9.run (qq15.run (qq22.run (qq31.run i)))))
                                                                       (qq33 : Rep qq31.stage qq30 qq32) => have qq66 := (fun (qq34 : Obj.El I) (qq35 : Reidx qq31.stage) (qq36 : (i : ShelfModel.Sample) → qq2 (qq9.run (qq15.run (qq22.run
                                                                       (qq31.run (qq35.run i)))))) (qq37 : Rep qq35.stage qq34 qq36) => have qq38 := (@ite_internal M (qq34 ∈ p') (Classical.propDecidable (qq34 ∈ p')) (ieval a qq34)
                                                                       (ieval b qq34) :); have qq39 := (@icond._proof_1 M (truthData (qq34 ∈ p')) (ieval a qq34) (ieval b qq34) :); have qq40 := (Rep.reidx (@Rep.reidx _ _ _ p' _
                                                                       (@Rep.reidx _ _ _ p' _ (@Rep.reidx _ _ _ p' qq10 qq11 qq15) qq22) qq31) qq35 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                                       (Type u_2)) _ I _ (fun i => qq2 (qq9.run (qq15.run (qq22.run (qq31.run (qq35.run i)))))) (@Transfer.Prog.models_empty qq35.stage) (@Rep.reidx _ _ _ I _
                                                                       (Rep.reidx qq25 qq31) qq35) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq41
                                                                       (@Transfer.tr_std qq35.stage Type Prop) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p' _ (fun i => qq10 (qq15.run
                                                                       (qq22.run (qq31.run (qq35.run i))))) qq42 qq40 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq34 _ qq36 qq43 qq37 :);
                                                                       have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) p' qq34) _ qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                                                       (fixed Prop) _ (ieval p' qq34) _ (fun i => qq10 (qq15.run (qq22.run (qq31.run (qq35.run i)))) (qq36 i)) (@Transfer.Prog.models_empty qq35.stage) qq45 :);
                                                                       have qq47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ M _
                                                                       (fun i => qq4 (qq9.run (qq15.run (qq22.run (qq31.run (qq35.run i)))))) (@Transfer.Prog.models_empty qq35.stage) (@Rep.reidx _ _ _ M _
                                                                       (@Rep.reidx _ _ _ M _ qq27 qq31) qq35) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (qq34 ∈ p')) _ (fun i => qq10 (qq15.run
                                                                       (qq22.run (qq31.run (qq35.run i)))) (qq36 i)) qq48 (Transfer.rep_truthData (qq34 ∈ p') _ qq47) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                                       (GermKit.U.standard (Type u_1)) _ M _ (fun i => qq4 (qq9.run (qq15.run (qq22.run (qq31.run (qq35.run i)))))) qq41 (@Rep.reidx _ _ _ M _
                                                                       (@Rep.reidx _ _ _ M _ qq27 qq31) qq35) :); have qq51 := (Rep.reidx (@Rep.reidx _ qq18 _ a _ (@Rep.reidx _ qq18 _ a qq16 qq17 qq22) qq31) qq35 :);
                                                                       have qq52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq18 _ a _ (fun i => qq16 (qq22.run (qq31.run (qq35.run i)))) qq50 qq51 :);
                                                                       have qq53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq34 _ qq36 qq52 qq37 :); have qq54 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@ieval._proof_1 I M a qq34) _ qq53 :); let qq55 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                       Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty M) (truthData (qq34 ∈ p')) :); have qq56 := (@Transfer.Prog.models_push qq35.stage
                                                                       ((_ : (_ : PUnit.{1}) × Type u_1) × Prop) (fun ρ => ρ.1.2) M qq55 (ieval a qq34) (fun i => ⟨⟨PUnit.unit, qq4 (qq9.run (qq15.run (qq22.run (qq31.run
                                                                       (qq35.run i)))))⟩, qq10 (qq15.run (qq22.run (qq31.run (qq35.run i)))) (qq36 i)⟩) (fun i => qq16 (qq22.run (qq31.run (qq35.run i))) (qq36 i)) qq49 qq54 :);
                                                                       have qq57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq18 _ b _ (fun i => qq23 (qq31.run (qq35.run i))) qq50 (@Rep.reidx _ qq18 _ b _
                                                                       (@Rep.reidx _ qq18 _ b qq23 qq24 qq31) qq35) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq34 _ qq36 qq57 qq37 :);
                                                                       have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I M b qq34) _ qq58 :); have qq60 := (@Transfer.Prog.models_push qq35.stage
                                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) M (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Prop) (fun ρ => ρ.1.2) M qq55
                                                                       (ieval a qq34)) (ieval b qq34) (fun i => ⟨⟨⟨PUnit.unit, qq4 (qq9.run (qq15.run (qq22.run (qq31.run (qq35.run i)))))⟩, qq10 (qq15.run (qq22.run (qq31.run (qq35.run i))))
                                                                       (qq36 i)⟩, qq16 (qq22.run (qq31.run (qq35.run i))) (qq36 i)⟩) (fun i => qq23 (qq31.run (qq35.run i)) (qq36 i)) qq56 qq59 :);
                                                                       have qq61 := (Transfer.rep_rewrite _ _ _ qq38 _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq39 _ qq60) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       ρ.1.2 → ρ.2) qq18 _ qq30 _ (fun i => qq32 (qq35.run i)) qq50 (@Rep.reidx _ qq18 _ qq30 qq32 qq33 qq35) :); have qq63 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       ρ.1.1.2) I _ qq34 _ qq36 qq62 qq37 :); have qq64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I M qq30 qq34) _ qq63 :); (Transfer.tr_eq _ _ _
                                                                       (ieval qq30 qq34) _ _ qq61 qq64 :) :); (@Transfer.tr_all qq31.stage I (fun i => qq2 (qq9.run (qq15.run (qq22.run (qq31.run i))))) (fun i =>
                                                                       (if i ∈ p' then ieval a i else ieval b i) = ieval qq30 i) (fun i i_1 => (if qq10 (qq15.run (qq22.run (qq31.run i))) i_1 then qq16 (qq22.run (qq31.run i)) i_1 else qq23
                                                                       (qq31.run i) i_1) = qq32 i i_1) (Rep.reidx qq25 qq31) qq66 :) :); have qq69 := (@Transfer.tr_ex qq22.stage qq18 (fun i => qq2 (qq9.run (qq15.run (qq22.run i))) → qq4
                                                                       (qq9.run (qq15.run (qq22.run i)))) (fun g => ∀ (i : Obj.El I), (if i ∈ p' then ieval a i else ieval b i) = ieval g i) (fun i g => ∀ (i_1 : qq2 (qq9.run (qq15.run
                                                                       (qq22.run i)))), (if qq10 (qq15.run (qq22.run i)) i_1 then qq16 (qq22.run i) i_1 else qq23 i i_1) = g i_1) qq29 qq68 :); have qq72 := (fun (qq70 : ShelfModel.Sample) =>
                                                                       @AutoInt.solve (qq2 (qq9.run (qq15.run (qq22.run qq70)))) (qq4 (qq9.run (qq15.run (qq22.run qq70)))) (fun i => if qq10 (qq15.run (qq22.run qq70)) i then qq16
                                                                       (qq22.run qq70) i else qq23 qq70 i) :); (Transfer.doneBase qq22.stage _ (Transfer.finish _ _ qq69 qq72) :) :); (Transfer.discharge _ _ qq18 _ _ qq21 qq74 :) :);
                                                                       (Transfer.discharge _ _ qq18 _ _ qq14 qq75 :) :); (Transfer.discharge _ _ (IPred I) _ _ qq8 qq76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type
                                                                       (u_1 + 1)) (Type u_1)) qq77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_2 + 1)) (Type u_2)) qq79 :)
                                                                     exact AutoInt.of_spec (Transfer.doneClose _ _ qq81)))

theorem Boxed.split {D : I → Obj} (q : IPred I) {x : ∀ i, D i}
    (l : Boxed (fun a : ISub q => x (ival a)))
    (r : Boxed (fun a : ISub (otherSide q) => x (ival a))) : Boxed x :=
  IsInternal.split q l r

theorem IsPredicate.split (q : IPred I) {x : I → Prop}
    (l : IsPredicate (fun a : ISub q => x (ival a)))
    (r : IsPredicate (fun a : ISub (otherSide q) => x (ival a))) : IsPredicate x :=
  (predicate_iff x).mpr
    (IsInternal.split q ((predicate_iff _).mp l) ((predicate_iff _).mp r))

section

theorem Reward.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Reward) :=
  DifRule.of_split Reward.split

theorem Reward.ifRule : IfRule (fun _ : I => G.R) Reward :=
  (Reward.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem Penalty.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Penalty) :=
  DifRule.of_split Penalty.split

theorem Penalty.ifRule : IfRule (fun _ : I => G.R) Penalty :=
  (Penalty.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem TwoWay.difRule : DifRule (fun _ : I => G.R) (fun _ _ => TwoWay) :=
  DifRule.of_split TwoWay.split

theorem TwoWay.ifRule : IfRule (fun _ : I => G.R) TwoWay :=
  (TwoWay.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem Global.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Global) :=
  DifRule.of_split Global.split

theorem Global.ifRule : IfRule (fun _ : I => G.R) Global :=
  (Global.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

theorem IsPredicate.difRule : DifRule (fun _ : I => Prop) (fun _ _ => IsPredicate) :=
  DifRule.of_split IsPredicate.split

theorem IsPredicate.ifRule : IfRule (fun _ : I => Prop) IsPredicate :=
  (IsPredicate.difRule (I := I)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {D : I → Obj}

theorem Boxed.difRule : DifRule (fun i => (D i).El) (fun _ _ => Boxed) :=
  DifRule.of_split Boxed.split

theorem Boxed.ifRule : IfRule (fun i => (D i).El) Boxed :=
  (Boxed.difRule (D := D)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {α : I → Sort u}

theorem Knotted.difRule : DifRule α (fun _ _ => Knotted) :=
  DifRule.of_split Knotted.split

theorem Knotted.ifRule : IfRule α Knotted :=
  (Knotted.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

theorem Petit.difRule : DifRule α (fun _ _ => Petit) :=
  DifRule.of_split Petit.split

theorem Petit.ifRule : IfRule α Petit :=
  (Petit.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
  {U : RSpace} [∀ i, RLaw (α i) U]

theorem Richly.difRule : DifRule α (fun _ _ => Richly) :=
  DifRule.of_split (fun q => Richly.split q)

theorem Richly.ifRule : IfRule α Richly :=
  (Richly.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end
