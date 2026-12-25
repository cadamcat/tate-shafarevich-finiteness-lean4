-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Window
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.WidePi
public import OAI.NumberTheory.RankCircuits.Rich.Glue
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {I : Obj} {a b : I → z.sig.Wire}

/-- `Low` Fast on cold side: stamps through given depth. -/
def Slow {z : Input} {I : Obj} (d : I → ℝˢ) {a : I → z.sig.Wire}
    (U : ∀ i, (C z).Zone (a i)) :=
  ∃ s : ∀ i, Stamp (a i), Boxed s ∧ ∀ i, (s i).Calls (d i) (U i)

/-- `Low` Fast on hot side: via plans (no depth accounting). -/
def Flash {z : Input} {I : Obj} {a : I → z.sig.Wire} (U : ∀ i, (H z).Zone (a i)) :=
  ∃ E : ∀ i, Plan (a i), Wide E ∧ ∀ i, (ambient z).zone (E i) = U i

namespace Slow

variable {d : I → ℝˢ} {U : ∀ i, (C z).Zone (a i)}

theorem mono (h : Slow d U) {e : I → ℝˢ} (l : ∀ i, d i ≤ e i) : Slow e U :=
  let ⟨s,k,u⟩ := h; ⟨s,k,fun i => (u i).mono (l i)⟩

theorem pull (h : Slow d U) {J : Obj} {g : J → I} (hg : IsInternal g) :
    Slow (fun j => d (g j)) (fun j => U (g j)) :=
  let ⟨_,k,u⟩ := h; ⟨_,k.pull hg,fun _ => u _⟩

theorem split (p q : IPred I) (pq : ∀ i, i ∈ q ↔ i ∉ p)
    (l : Slow (fun j : ISub p => d (ival j)) (fun j => U (ival j)))
    (r : Slow (fun j : ISub q => d (ival j)) (fun j => U (ival j))) :
    Slow d U := by
  have : q = otherSide p := ipred_ext (fun i => (pq i).trans mem_other.symm)
  subst q
  obtain ⟨s,a',u⟩ := l
  obtain ⟨t,b,v⟩ := r
  obtain ⟨x,rfl,rfl⟩ := reunite (fun i => Stamp (a i)) p s t
  exact ⟨x,Boxed.split p a' b,ival_cover p u v⟩

open Classical in
theorem piece {dV dW : I → ℝˢ} {V W : ∀ i, (C z).Zone (a i)}
    (p : I → Prop) (hp : IsPredicate p)
    (e : ∀ i, p i → U i = V i ∧ dV i ≤ d i)
    (f : ∀ i, ¬p i → U i = W i ∧ dW i ≤ d i)
    (l : Slow dV V) (r : Slow dW W) : Slow d U := by
  obtain ⟨s,a,u⟩ := l
  obtain ⟨t,b,v⟩ := r
  refine ⟨_,Boxed.ifRule p _ _ hp a b,fun i => ?_⟩
  split_ifs with h
  · rw [(e i h).1]; exact (u i).mono (e i h).2
  · rw [(f i h).1]; exact (v i).mono (f i h).2

end Slow

namespace Flash

variable {U : ∀ i, (H z).Zone (a i)}

theorem pull (h : Flash U) {J : Obj} {g : J → I} (hg : IsInternal g) :
    Flash (fun j => U (g j)) :=
  let ⟨_,k,u⟩ := h; ⟨_,k.pull hg,fun _ => u _⟩

theorem split (p q : IPred I) (pq : ∀ i, i ∈ q ↔ i ∉ p)
    (l : Flash (fun j : ISub p => U (ival j)))
    (r : Flash (fun j : ISub q => U (ival j))) :
    Flash U := by
  have : q = otherSide p := ipred_ext (fun i => (pq i).trans mem_other.symm)
  subst q
  obtain ⟨s,h,u⟩ := l
  obtain ⟨t,k,v⟩ := r
  obtain ⟨E,rfl,rfl⟩ := reunite (fun i => Plan (a i)) p s t
  exact ⟨E,⟨IsInternal.split p h.g k.g,Boxed.split p h.x k.x⟩,ival_cover p u v⟩

theorem piece {V W : ∀ i, (H z).Zone (a i)}
    {p : I → Prop} (hp : IsPredicate p)
    (e : ∀ i, p i → U i = V i) (f : ∀ i, ¬p i → U i = W i)
    (l : Flash V) (r : Flash W) : Flash U := by
  obtain ⟨q,h⟩ := hp
  apply split q (otherSide q) (fun _ => mem_other)
  · simp_rw [fun i => e _ ((h _).mpr (ival_mem i))]
    exact l.pull (by (set_option backward.isDefEq.respectTransparency false in
                      have qq49 := fun (qq1 : ShelfModel.Stage) => have qq47 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                        (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4
                        (@Transfer.tr_std qq1 Type Prop) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq46 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop)
                        (qq9 : Rep qq7.stage q qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
                        (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ qq8 qq10 qq9 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq11 :);
                        have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (ISub q) _ (fun i => Subtype (qq8 i)) (@Transfer.Prog.models_empty qq7.stage) qq12 :);
                        have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run i)) qq13 (Rep.reidx qq3 qq7) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        ρ.1.2 → ρ.2) _ _ qq14 :); have qq40 := (fun (qq16 : Obj.El (NSA.Arr (ISub q) I)) (qq17 : Reidx qq7.stage) (qq18 : (i : ShelfModel.Sample) → Subtype (qq8 (qq17.run i)) → qq2 (qq7.run (qq17.run i)))
                        (qq19 : Rep qq17.stage qq16 qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage)
                        (Rep.reidx (Rep.reidx qq3 qq7) qq17) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq8 (qq17.run i)) qq20 (Rep.reidx qq9 qq17) :);
                        have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq21 :); have qq38 := (fun (qq23 : Obj.El (ISub q)) (qq24 : Reidx qq17.stage) (qq25 : (i : ShelfModel.Sample) → Subtype (qq8 (qq17.run
                        (qq24.run i)))) (qq26 : Rep qq24.stage qq23 qq25) => have qq27 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq17) qq24 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                        (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ q _ (fun i => qq8
                        (qq17.run (qq24.run i))) qq28 (Rep.reidx (Rep.reidx qq9 qq17) qq24) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub q) _ qq23 _ qq25 qq29 qq26 :);
                        have qq31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q qq23) _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (ISub q) _ (fun i => Subtype (qq8
                        (qq17.run (qq24.run i)))) (@Transfer.Prog.models_empty qq24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq29) :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                        (fun i => qq2 (qq7.run (qq17.run (qq24.run i)))) qq32 qq27 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (ISub q) I) _ qq16 _ (fun i => qq18 (qq24.run i)) qq33
                        (Rep.reidx qq19 qq24) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ISub q) _ qq23 _ qq25 qq34 qq26 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                        (ISub q) I qq16 qq23) _ qq35 :); (Transfer.tr_eq _ _ (ival qq23) (ieval qq16 qq23) _ _ qq31 qq36 :) :); (Transfer.tr_all (ISub q) _ (fun i => ival i = ieval qq16 i) (fun i i_1 =>
                        i_1.val = qq18 i i_1) qq22 qq38 :) :); have qq41 := (@Transfer.tr_ex qq7.stage (NSA.Arr (ISub q) I) (fun i => Subtype (qq8 i) → qq2 (qq7.run i)) (fun g => ∀ (i : Obj.El (ISub q)), ival i = ieval g i) (fun i g =>
                        ∀ (i_1 : Subtype (qq8 i)), i_1.val = g i_1) qq15 qq40 :); have qq44 := (fun (qq42 : ShelfModel.Sample) => @AutoInt.solve (Subtype (qq8 qq42)) (qq2 (qq7.run qq42)) Subtype.val :); (Transfer.doneBase qq7.stage _
                        (Transfer.finish _ _ qq41 qq44) :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq47 :)
                      exact AutoInt.of_spec (Transfer.doneClose _ _ qq49)))
  · simp_rw [fun i => f _ (mt (h _).mp (mem_other.mp (ival_mem i)))]
    exact r.pull (by (set_option backward.isDefEq.respectTransparency false in
                      let qq14 := ISub (otherSide q)
                      let qq19 := NSA.Arr qq14 I
                      have qq54 := fun (qq1 : ShelfModel.Stage) => have qq52 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                        (Type u_1)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq4
                        (@Transfer.tr_std qq1 Type Prop) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq51 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → Prop)
                        (qq9 : Rep qq7.stage q qq8) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
                        (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ qq8 qq10 qq9) :); have qq12 := (@Transfer.Prog.models_push qq7.stage
                        ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (otherSide q) (fun i => ⟨PUnit.unit, qq2
                        (qq7.run i)⟩) (fun i i_1 => ¬qq8 i i_1) qq10 qq11 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq12 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                        (Type u_1)) _ qq14 _ (fun i => { i_1 // ¬qq8 i i_1 }) (@Transfer.Prog.models_empty qq7.stage) qq13 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2
                        (qq7.run i)) qq15 (Rep.reidx qq3 qq7) :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq16 :); have qq45 := (fun (qq18 : Obj.El qq19) (qq20 : Reidx qq7.stage)
                        (qq21 : (i : ShelfModel.Sample) → { i_1 // ¬qq8 (qq20.run i) i_1 } → qq2 (qq7.run (qq20.run i))) (qq22 : Rep qq20.stage qq18 qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                        (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq20.run i))) (@Transfer.Prog.models_empty qq20.stage) (Rep.reidx (Rep.reidx qq3 qq7) qq20) :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _
                        (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq23 (@Rep.reidx _ _ _ q qq8 qq9 qq20)) :); have qq25 := (@Transfer.Prog.models_push qq20.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (otherSide q) (fun i => ⟨PUnit.unit, qq2 (qq7.run (qq20.run i))⟩) (fun i i_1 => ¬qq8
                        (qq20.run i) i_1) qq23 qq24 :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ qq25 :); have qq43 := (fun (qq27 : Obj.El qq14) (qq28 : Reidx qq20.stage)
                        (qq29 : (i : ShelfModel.Sample) → { i_1 // ¬qq8 (qq20.run (qq28.run i)) i_1 }) (qq30 : Rep qq28.stage qq27 qq29) => have qq31 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq20) qq28 :);
                        have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq20.run (qq28.run i)))) (@Transfer.Prog.models_empty qq28.stage) qq31 :);
                        have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq32 (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq8 qq9 qq20) qq28)) :);
                        have qq34 := (@Transfer.Prog.models_push qq28.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                        (Type u_1)) Transfer.Prog.empty I) (otherSide q) (fun i => ⟨PUnit.unit, qq2 (qq7.run (qq20.run (qq28.run i)))⟩) (fun i i_1 => ¬qq8 (qq20.run (qq28.run i)) i_1) qq32 qq33 :); have qq35 := (Transfer.Prog.models_push _
                        (fun ρ => Subtype ρ.2) qq14 _ qq27 _ qq29 qq34 qq30 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I (otherSide q) qq27) _ qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                        (GermKit.U.standard (Type u_1)) _ qq14 _ (fun i => { i_1 // ¬qq8 (qq20.run (qq28.run i)) i_1 }) (@Transfer.Prog.models_empty qq28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ qq34) :);
                        have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => qq2 (qq7.run (qq20.run (qq28.run i)))) qq37 qq31 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
                        ρ.1.2 → ρ.2) qq19 _ qq18 _ (fun i => qq21 (qq28.run i)) qq38 (Rep.reidx qq22 qq28) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq14 _ qq27 _ qq29 qq39 qq30 :);
                        have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq14 I qq18 qq27) _ qq40 :); (Transfer.tr_eq _ _ (ival qq27) (ieval qq18 qq27) _ _ qq36 qq41 :) :); (@Transfer.tr_all qq20.stage qq14 (fun i =>
                        { i_1 // ¬qq8 (qq20.run i) i_1 }) (fun i => ival i = ieval qq18 i) (fun i i_1 => i_1.val = qq21 i i_1) qq26 qq43 :) :); have qq46 := (@Transfer.tr_ex qq7.stage qq19 (fun i => { i_1 // ¬qq8 i i_1 } → qq2 (qq7.run i))
                        (fun g => ∀ (i : Obj.El qq14), ival i = ieval g i) (fun i g => ∀ (i_1 : { i_1 // ¬qq8 i i_1 }), i_1.val = g i_1) qq17 qq45 :); have qq49 := (fun (qq47 : ShelfModel.Sample) => @AutoInt.solve ({ i // ¬qq8 qq47 i })
                        (qq2 (qq7.run qq47)) Subtype.val :); (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq46 qq49) :) :); (Transfer.discharge _ _ (IPred I) _ _ qq6 qq51 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq52 :)
                      exact AutoInt.of_spec (Transfer.doneClose _ _ qq54)))
