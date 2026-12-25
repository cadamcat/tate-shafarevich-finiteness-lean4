-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Audition
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

open Tally
variable {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
variable (h : Legal A) (e : (Πₕ i, A i) ≃ₕ V)

omit [Big G] in
theorem hear_move {W : C.Obj} (j : V ≃ₕ W) (b a) (X Y) :
    hear b a (j.move X) (j.move Y) = hear b a X Y := by
  unfold hear
  split
  · simp only [Flag.tail_eq_val,← Iso.move_shift,← Iso.move_sup]
    simp only [Flag.d_sq_pair,Iso.pair_move]
  simp [Flag.d_sq_pair]

omit [Big G] in
theorem hear_sum {X Y : ∀ i, (A i).Flag} {lx : Legal X} {ly : Legal Y} (b a) :
    hear b a (Flag.pi X h lx) (Flag.pi Y h ly) = Scale.sum (fun i => hear b a (X i) (Y i)) := by
  unfold hear
  by_cases z : b = off <;> simp [z,Flag.d_sq_pi,Flag.tail_sq_pi]

omit [Big G] in
include h in
set_option maxRecDepth 100000 in
theorem pi_join {J : NSA.Obj.{0}} [G.Small J] (U : ∀ i, J → (A i).Sub)
    (l : Legal U) :
    Sub.pi (fun i => ⋁ₕ j, U i j) = ⋁ₕ j, Sub.pi (fun i => U i j) := by
  have p4hJ : Legal (fun i => ⋁ₕ j, U i j) := legal_fun fun K x hx => Plot.app (Plot.app ((Sub.legal_join.app (legal_auto J)).app (fun _ => plot_proof fun _ => ‹G.Small J›) K) (Legal.map h hx)) (Legal.map l hx)
  have p4hU : ∀ i, Legal (U i) := fun i => l.app (legal_auto i)
  have p4hU2 : ∀ j, Legal (fun i => U i j) := fun j => legal_fun fun K x hx => Plot.app (l.map hx) (legal_auto j K)
  have p4hI : ∀ i, Legal (fun j => (Hom.single A i).image (U i j)) := fun i =>
    by exact fun I_1 => plot_fun fun J_1 r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1) (legal_auto (A i) J_1) :) (legal_auto (pi fun j => A j) J_1) :) (legal_auto (Hom.single A i) J_1) :) (Plot.app
    (p4hU i J_1) a :) :)
  have p4hI2 : Legal (fun i => ⋁ₕ j, (Hom.single A i).image (U i j)) := by exact fun (I_1 : Probe) => @plot_fun.{1, 1, 1, 2} I_1 (fun (i : NSA.Obj.El.{3} (Probe.obj I_1)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj I_1))
                                                                             (x : NSA.Obj.El.{0} I) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj I_1)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj I_1)) (x : NSA.Obj.El.{0} I) =>
                                                                             @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj I_1))
                                                                             (i_1 : NSA.Obj.El.{0} I) => @Sub.join G k C J ‹Scale.Small.{0} G J› (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) fun
                                                                             (j : NSA.Obj.El.{0} J) => @Hom.image G k C (A i_1) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)
                                                                             (@Hom.single G k C I ‹Scale.Small.{0} G I› A i_1) (U i_1 j)) fun (J_1 : Probe) (r : NSA.Obj.El.{3} (Arr.{3, 3} (Probe.obj J_1) (Probe.obj I_1)))
                                                                             (x : NSA.Obj.El.{3} (Probe.obj J_1) → NSA.Obj.El.{0} I) (a : @Plot.{1, 1} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I)
                                                                             (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) x) => @Plot.app.{2, 1, 2, 2} J_1 (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} J → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} J → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) =>
                                                                             @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))
                                                                             (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} J) (fun (a : NSA.Obj.El.{0} J) => @Obj.Sub G k C
                                                                             (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} J) fun
                                                                             (x : NSA.Obj.El.{0} J) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} J → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) =>
                                                                             @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                             @Sub.join G k C J ‹Scale.Small.{0} G J› (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@Plot.app.{2, 1, 2, 2} J_1 (fun
    (i : NSA.Obj.El.{3} (Probe.obj J_1)) => @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : @HX.Obj G k C) => (NSA.Obj.El.{0} J → @Obj.Sub G k C x) → @Obj.Sub G k C x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
    (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                             (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : @HX.Obj G k C) =>
                                                                               @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} J → @Obj.Sub G k C x) (fun (U : NSA.Obj.El.{0} J → @Obj.Sub G k C x) => @Obj.Sub G k C x)
                                                                               (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} J) (fun
                                                                               (a : NSA.Obj.El.{0} J) => @Obj.Sub G k C x) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} J) fun (x_1 : NSA.Obj.El.{0} J) =>
                                                                               @Sub.instLawZoneSpace G k C x) fun (x_1 : NSA.Obj.El.{0} J → @Obj.Sub G k C x) => @Sub.instLawZoneSpace G k C x) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               @Sub.join G k C J ‹Scale.Small.{0} G J›) (@Plot.app.{0, 1, 0, 2} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => Scale.Small.{0} G J) (fun
                                                                               (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Scale.Small.{0} G J) => {X : @HX.Obj G k C} → (NSA.Obj.El.{0} J → @Obj.Sub G k C X) → @Obj.Sub G k C X)
                                                                               (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                               (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               instLawTrivialSpaceUnit (Scale.Small.{0} G J)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Scale.Small.{0} G J) =>
                                                                               @instLawForallHom.{2, 1, 2, 2} (@HX.Obj G k C) (fun (X : @HX.Obj G k C) => (NSA.Obj.El.{0} J → @Obj.Sub G k C X) → @Obj.Sub G k C X)
                                                                               (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                               (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C)) (@instLawProdInternalSpaceDynZoneSpace G k C) fun
                                                                               (x : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} J → @Obj.Sub G k C x) (fun (U : NSA.Obj.El.{0} J → @Obj.Sub G k C x) => @Obj.Sub G k C x)
                                                                               (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} J) (fun
                                                                               (a : NSA.Obj.El.{0} J) => @Obj.Sub G k C x) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} J) fun (x_1 : NSA.Obj.El.{0} J) =>
                                                                               @Sub.instLawZoneSpace G k C x) fun (x_1 : NSA.Obj.El.{0} J → @Obj.Sub G k C x) => @Sub.instLawZoneSpace G k C x) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               @Sub.join G k C J) (@Plot.app.{2, 1, 2, 2} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => Obj.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Obj.{0}) =>
                                                                               [Scale.Small.{0} G x] → {X : @HX.Obj G k C} → (NSA.Obj.El.{0} x → @Obj.Sub G k C X) → @Obj.Sub G k C X) (internalSpace.{2} Dyn.{1})
                                                                               (Space.hom.{0, 2} (trivialSpace.{0} Unit)
                                                                             (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                                (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))
                                                                               (@zoneSpace G k C)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Obj.{0}) => @instLawForallHom.{0, 1, 0, 2} (Scale.Small.{0} G x) (fun (inst : Scale.Small.{0} G x) => {X : @HX.Obj G k C} → (NSA.Obj.El.{0} x → @Obj.Sub G k C X) → @Obj.Sub G k C X) (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C))) (instLawTrivialSpaceUnit (Scale.Small.{0} G x)) fun (x_1 : Scale.Small.{0} G x) => @instLawForallHom.{2, 1, 2, 2} (@HX.Obj G k C) (fun (X : @HX.Obj G k C) => (NSA.Obj.El.{0} x → @Obj.Sub G k C X) → @Obj.Sub G k C X) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C)) (@instLawProdInternalSpaceDynZoneSpace G k C) fun (x_2 : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} x → @Obj.Sub G k C x_2) (fun (U : NSA.Obj.El.{0} x → @Obj.Sub G k C x_2) => @Obj.Sub G k C x_2) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x) (fun (a : NSA.Obj.El.{0} x) => @Obj.Sub G k C x_2) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} x) fun (x : NSA.Obj.El.{0} x) => @Sub.instLawZoneSpace G k C x_2) fun (x : NSA.Obj.El.{0} x → @Obj.Sub G k C x_2) => @Sub.instLawZoneSpace G k C x_2) (fun (x : NSA.Obj.El.{3} (Probe.obj J_1)) => @Sub.join G k C) (@Sub.legal_join G k C J_1) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => J) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (NSA.instAllLegalEl.{1} (@GermKit.U.standard.{2} (Type 1) Type)) J J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => ‹Scale.Small.{0} G J›) (@plot_proof J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => Scale.Small.{0} G J) fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => ‹Scale.Small.{0} G J›)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => @pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@legal_auto.{2, 2} (@HX.Obj G k C) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (@instLawProdInternalSpaceDynZoneSpace G k C) (@Obj.instAllLegal G k C) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) J_1)) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) (j : NSA.Obj.El.{0} J) => @Hom.image G k C (A (x i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)
                                                                               (@Hom.single G k C I ‹Scale.Small.{0} G I› A (x i)) (U
                                                                               (x i) j)) (@plot_fun.{1, 1, 1, 2} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} J) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} J) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (j : NSA.Obj.El.{0} J) => @Hom.image G k C (A (x i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@Hom.single G k C I ‹Scale.Small.{0} G I› A (x i)) (U (x i) j)) fun (J_2 : Probe) (r : NSA.Obj.El.{3} (Arr.{3, 3} (Probe.obj J_2) (Probe.obj J_1))) (x_1 : NSA.Obj.El.{3} (Probe.obj J_2) → NSA.Obj.El.{0} J) (a_1 : @Plot.{1, 1} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} J) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} J) x_1) => @Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@zoneSpace G k C) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Sub.instLawZoneSpace G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@Hom.single G k C I ‹Scale.Small.{0} G I› A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x_2 : @Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) => @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) → @Obj.Sub G k C
    (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) =>
       A j)) (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.instLawZoneSpace G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x_2 : @Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) => @instLawForallHom.{2, 1, 2, 2} (@Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (fun (U : @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@zoneSpace G k C) (@zoneSpace G k C) (@Sub.instLawZoneSpace G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) fun (x : @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x_2 : @HX.Obj G k C) => @Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) x_2 → @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) → @Obj.Sub G k C x_2) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x_2 : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (@Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) x_2) (fun (f : @Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) x_2) => @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) → @Obj.Sub G k C x_2) (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)) (@Hom.instLawZoneSpace G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) x_2) fun (x_3 : @Hom G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) x_2) => @instLawForallHom.{2, 1, 2, 2} (@Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (fun (U : @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) => @Obj.Sub G k C x_2) (@zoneSpace G k C) (@zoneSpace G k C) (@Sub.instLawZoneSpace G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) fun (x : @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2)
    (Probe.obj J_1) r i)))) => @Sub.instLawZoneSpace G k C x_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @HX.Obj G k C) => {Y : @HX.Obj G k C} → @Hom G k C x Y → @Obj.Sub G k C x → @Obj.Sub G k C Y) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (@HX.Obj G k C) (fun (Y : @HX.Obj G k C) => @Hom G k C x Y → @Obj.Sub G k C x → @Obj.Sub G k C Y) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (@instLawProdInternalSpaceDynZoneSpace G k C) fun (x_2 : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (@Hom G k C x x_2) (fun (f : @Hom G k C x x_2) => @Obj.Sub G k C x → @Obj.Sub G k C x_2) (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)) (@Hom.instLawZoneSpace G k C x x_2) fun (x_3 : @Hom G k C x x_2) => @instLawForallHom.{2, 1, 2, 2} (@Obj.Sub G k C x) (fun (U : @Obj.Sub G k C x) => @Obj.Sub G k C x_2) (@zoneSpace G k C) (@zoneSpace G k C) (@Sub.instLawZoneSpace G k C x) fun (x : @Obj.Sub G k C x) => @Sub.instLawZoneSpace G k C x_2) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C) (@Hom.legal_image G k C J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => A) (h J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)) (@Plot.app.{4, 0, 4, 1} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (internalSpace.{4} Dyn.{3}) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) =>
    instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) (fun (x_2 : NSA.Obj.El.{3} (Probe.obj J_2)) => x) (@Plot.asLegal.{0, 1} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) x a J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i) (@Plot.app.{4, 3, 4, 4} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r) (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => i) (plot_id J_2))))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@legal_auto.{2, 2} (@HX.Obj G k C) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (@instLawProdInternalSpaceDynZoneSpace G k C) (@Obj.instAllLegal G k C) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) J_2)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I ‹Scale.Small.{0} G I› A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @Hom G k C (A x) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @Hom.instLawZoneSpace G k C (A x) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I ‹Scale.Small.{0} G I› A) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I → @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I → @HX.Obj G k C) => (i : NSA.Obj.El.{0} I) → @Hom G k C (x i) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => x j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun
    (a : NSA.Obj.El.{0} I) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (instLawElInternalSpaceDyn.{0} I) fun (x : NSA.Obj.El.{0} I) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I → @HX.Obj G k C) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{0} I) => @Hom G k C (x i) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => x j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun (x_2 : NSA.Obj.El.{0} I) => @Hom.instLawZoneSpace G k C (x x_2) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => x j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I ‹Scale.Small.{0} G I›) (@Plot.app.{0, 1, 0, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => Scale.Small.{0} G I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Scale.Small.{0} G I) => (A : NSA.Obj.El.{0} I → @HX.Obj G k C) → (i : NSA.Obj.El.{0} I) → @Hom G k C (A i) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => A j)) (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawTrivialSpaceUnit (Scale.Small.{0} G I)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Scale.Small.{0} G I) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} I → @HX.Obj G k C) (fun (A : NSA.Obj.El.{0} I → @HX.Obj G k C) => (i : NSA.Obj.El.{0} I) → @Hom G k C (A i) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => A j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (a : NSA.Obj.El.{0} I) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (instLawElInternalSpaceDyn.{0} I) fun (x : NSA.Obj.El.{0} I) => @instLawProdInternalSpaceDynZoneSpace G k C) fun (x_2 : NSA.Obj.El.{0} I → @HX.Obj G k C) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{0} I) => @Hom G k C (x_2 i) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => x_2 j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun (x_3 : NSA.Obj.El.{0} I) => @Hom.instLawZoneSpace G k C (x_2 x_3) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => x_2 j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => Obj.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Obj.{0}) =>
    [inst : Scale.Small.{0} G x] → (A : NSA.Obj.El.{0} x → @HX.Obj G k C) → (i : NSA.Obj.El.{0} x) → @Hom G k C (A i) (@pi G k C x inst fun (j : NSA.Obj.El.{0} x) =>
      A j)) (internalSpace.{2} Dyn.{1}) (Space.hom.{0, 2} (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Obj.{0}) => @instLawForallHom.{0, 1, 0, 2} (Scale.Small.{0} G x) (fun (inst : Scale.Small.{0} G x) => (A : NSA.Obj.El.{0} x → @HX.Obj G k C) → (i : NSA.Obj.El.{0} x) → @Hom G k C (A i) (@pi G k C x inst fun (j : NSA.Obj.El.{0} x) => A j)) (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))) (instLawTrivialSpaceUnit (Scale.Small.{0} G x)) fun (x_2 : Scale.Small.{0} G x) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} x → @HX.Obj G k C) (fun (A : NSA.Obj.El.{0} x → @HX.Obj G k C) => (i : NSA.Obj.El.{0} x) → @Hom G k C (A i) (@pi G k C x x_2 fun (j : NSA.Obj.El.{0} x) => A j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x) (fun (a : NSA.Obj.El.{0} x) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (instLawElInternalSpaceDyn.{0} x) fun (x : NSA.Obj.El.{0} x) => @instLawProdInternalSpaceDynZoneSpace G k C) fun (x_3 : NSA.Obj.El.{0} x → @HX.Obj G k C) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x) (fun (i : NSA.Obj.El.{0} x) => @Hom G k C (x_3 i) (@pi G k C x x_2 fun (j : NSA.Obj.El.{0} x) => x_3 j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} x) fun (x_4 : NSA.Obj.El.{0} x) => @Hom.instLawZoneSpace G k C (x_3 x_4) (@pi G k C x x_2 fun (j : NSA.Obj.El.{0} x) => x_3 j)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C) (@Hom.legal_single G k C J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => I) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (NSA.instAllLegalEl.{1} (@GermKit.U.standard.{2} (Type 1) Type)) I J_2)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => ‹Scale.Small.{0} G I›) (@plot_proof J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => Scale.Small.{0} G I) fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) =>
    ‹Scale.Small.{0} G I›)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => A) (h J_2)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)) (@Plot.app.{4, 0, 4, 1} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (internalSpace.{4} Dyn.{3}) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) (fun (x_2 : NSA.Obj.El.{3} (Probe.obj J_2)) => x) (@Plot.asLegal.{0, 1} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) x a J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i) (@Plot.app.{4, 3, 4, 4} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r) (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => i) (plot_id J_2))))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => U (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)) (x_1 i)) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x_2 : NSA.Obj.El.{0} J) => @Obj.Sub G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x_2 : NSA.Obj.El.{0} J) => @Sub.instLawZoneSpace G k C (A (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => U (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => NSA.Obj.El.{0} J → @Obj.Sub G k C (A x)) (internalSpace.{1} Dyn.{0}) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} J) (fun (a : NSA.Obj.El.{0} J) => @Obj.Sub G k C (A x)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)
    (instLawElInternalSpaceDyn.{0} J) fun (x_2 : NSA.Obj.El.{0} J) => @Sub.instLawZoneSpace G k C
      (A x)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => U) (l J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)) (@Plot.app.{4, 0, 4, 1} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (internalSpace.{4} Dyn.{3}) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) (fun (x_2 : NSA.Obj.El.{3} (Probe.obj J_2)) => x) (@Plot.asLegal.{0, 1} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) x a J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i) (@Plot.app.{4, 3, 4, 4} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r) (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => i) (plot_id J_2)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x_1 i) a_1))
  have p4hI3 : ∀ j, Legal (fun i => (Hom.single A i).image (U i j)) := fun j =>
    by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (h J) a :) :) (legal_auto (pi fun j => A j) J) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J)
                                                   (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small G I›) :) (h J) :) a :) :) (Plot.app (p4hU2 j J) a :) :)
  have p4hI4 : Legal (fun j => ⋁ₕ i, (Hom.single A i).image (U i j)) := by exact fun (I_1 : Probe) => @plot_fun.{1, 1, 1, 2} I_1 (fun (i : NSA.Obj.El.{3} (Probe.obj I_1)) => NSA.Obj.El.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj I_1))
                                                                             (x : NSA.Obj.El.{0} J) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj I_1)) => instLawElInternalSpaceDyn.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj I_1)) (x : NSA.Obj.El.{0} J) =>
                                                                             @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj I_1))
                                                                             (j : NSA.Obj.El.{0} J) => @Sub.join G k C I ‹Scale.Small.{0} G I› (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) fun
                                                                             (i : NSA.Obj.El.{0} I) => @Hom.image G k C (A i) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)
                                                                             (@Hom.single G k C I ‹Scale.Small.{0} G I› A i) (U i j)) fun (J_1 : Probe) (r : NSA.Obj.El.{3} (Arr.{3, 3} (Probe.obj J_1) (Probe.obj I_1)))
                                                                             (x : NSA.Obj.El.{3} (Probe.obj J_1) → NSA.Obj.El.{0} J) (a : @Plot.{1, 1} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} J)
                                                                             (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} J) x) => @Plot.app.{2, 1, 2, 2} J_1 (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} I → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) =>
                                                                             @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))
                                                                             (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (a : NSA.Obj.El.{0} I) => @Obj.Sub G k C
                                                                             (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun
                                                                             (x : NSA.Obj.El.{0} I) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} I → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) =>
                                                                             @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                             @Sub.join G k C I ‹Scale.Small.{0} G I› (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@Plot.app.{2, 1, 2, 2} J_1 (fun
    (i : NSA.Obj.El.{3} (Probe.obj J_1)) => @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : @HX.Obj G k C) => (NSA.Obj.El.{0} I → @Obj.Sub G k C x) → @Obj.Sub G k C x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
    (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                             (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : @HX.Obj G k C) =>
                                                                               @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} I → @Obj.Sub G k C x) (fun (U : NSA.Obj.El.{0} I → @Obj.Sub G k C x) => @Obj.Sub G k C x)
                                                                               (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun
                                                                               (a : NSA.Obj.El.{0} I) => @Obj.Sub G k C x) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun (x_1 : NSA.Obj.El.{0} I) =>
                                                                               @Sub.instLawZoneSpace G k C x) fun (x_1 : NSA.Obj.El.{0} I → @Obj.Sub G k C x) => @Sub.instLawZoneSpace G k C x) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               @Sub.join G k C I ‹Scale.Small.{0} G I›) (@Plot.app.{0, 1, 0, 2} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => Scale.Small.{0} G I) (fun
                                                                               (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Scale.Small.{0} G I) => {X : @HX.Obj G k C} → (NSA.Obj.El.{0} I → @Obj.Sub G k C X) → @Obj.Sub G k C X)
                                                                               (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                               (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               instLawTrivialSpaceUnit (Scale.Small.{0} G I)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Scale.Small.{0} G I) =>
                                                                               @instLawForallHom.{2, 1, 2, 2} (@HX.Obj G k C) (fun (X : @HX.Obj G k C) => (NSA.Obj.El.{0} I → @Obj.Sub G k C X) → @Obj.Sub G k C X)
                                                                               (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                               (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C)) (@instLawProdInternalSpaceDynZoneSpace G k C) fun
                                                                               (x : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} I → @Obj.Sub G k C x) (fun (U : NSA.Obj.El.{0} I → @Obj.Sub G k C x) => @Obj.Sub G k C x)
                                                                               (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun
                                                                               (a : NSA.Obj.El.{0} I) => @Obj.Sub G k C x) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun (x_1 : NSA.Obj.El.{0} I) =>
                                                                               @Sub.instLawZoneSpace G k C x) fun (x_1 : NSA.Obj.El.{0} I → @Obj.Sub G k C x) => @Sub.instLawZoneSpace G k C x) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) =>
                                                                               @Sub.join G k C I) (@Plot.app.{2, 1, 2, 2} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => Obj.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Obj.{0}) =>
                                                                               [Scale.Small.{0} G x] → {X : @HX.Obj G k C} → (NSA.Obj.El.{0} x → @Obj.Sub G k C X) → @Obj.Sub G k C X) (internalSpace.{2} Dyn.{1})
                                                                               (Space.hom.{0, 2} (trivialSpace.{0} Unit)
                                                                             (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))
                                                                                (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))
                                                                               (@zoneSpace G k C)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : Obj.{0}) => @instLawForallHom.{0, 1, 0, 2} (Scale.Small.{0} G x) (fun (inst : Scale.Small.{0} G x) => {X : @HX.Obj G k C} → (NSA.Obj.El.{0} x → @Obj.Sub G k C X) → @Obj.Sub G k C X) (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C))) (instLawTrivialSpaceUnit (Scale.Small.{0} G x)) fun (x_1 : Scale.Small.{0} G x) => @instLawForallHom.{2, 1, 2, 2} (@HX.Obj G k C) (fun (X : @HX.Obj G k C) => (NSA.Obj.El.{0} x → @Obj.Sub G k C X) → @Obj.Sub G k C X) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C)) (@instLawProdInternalSpaceDynZoneSpace G k C) fun (x_2 : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} x → @Obj.Sub G k C x_2) (fun (U : NSA.Obj.El.{0} x → @Obj.Sub G k C x_2) => @Obj.Sub G k C x_2) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@zoneSpace G k C) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x) (fun (a : NSA.Obj.El.{0} x) => @Obj.Sub G k C x_2) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} x) fun (x : NSA.Obj.El.{0} x) => @Sub.instLawZoneSpace G k C x_2) fun (x : NSA.Obj.El.{0} x → @Obj.Sub G k C x_2) => @Sub.instLawZoneSpace G k C x_2) (fun (x : NSA.Obj.El.{3} (Probe.obj J_1)) => @Sub.join G k C) (@Sub.legal_join G k C J_1) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => I) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (NSA.instAllLegalEl.{1} (@GermKit.U.standard.{2} (Type 1) Type)) I J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => ‹Scale.Small.{0} G I›) (@plot_proof J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => Scale.Small.{0} G I) fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => ‹Scale.Small.{0} G I›)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => @pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@legal_auto.{2, 2} (@HX.Obj G k C) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (@instLawProdInternalSpaceDynZoneSpace G k C) (@Obj.instAllLegal G k C) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) J_1)) (fun
                                                                             (i : NSA.Obj.El.{3} (Probe.obj J_1)) (i_1 : NSA.Obj.El.{0} I) => @Hom.image G k C (A i_1) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)
                                                                               (@Hom.single G k C I ‹Scale.Small.{0} G I› A i_1) (U i_1
                                                                               (x i))) (@plot_fun.{1, 1, 1, 2} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} I) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (x : NSA.Obj.El.{0} I) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) (i_1 : NSA.Obj.El.{0} I) => @Hom.image G k C (A i_1) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@Hom.single G k C I ‹Scale.Small.{0} G I› A i_1) (U i_1 (x i))) fun (J_2 : Probe) (r : NSA.Obj.El.{3} (Arr.{3, 3} (Probe.obj J_2) (Probe.obj J_1))) (x_1 : NSA.Obj.El.{3} (Probe.obj J_2) → NSA.Obj.El.{0} I) (a_1 : @Plot.{1, 1} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) x_1) => @Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Obj.Sub G k C (A (x_1 i))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @Obj.Sub G k C (A (x_1 i))) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@zoneSpace G k C) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Sub.instLawZoneSpace G k C (A (x_1 i))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @Obj.Sub G k C (A (x_1 i))) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C (A (x_1 i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@Hom.single G k C I ‹Scale.Small.{0} G I› A (x_1 i))) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom G k C (A (x_1 i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @Hom G k C (A (x_1 i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) => @Obj.Sub G k C (A (x_1 i)) → @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.instLawZoneSpace G k C (A (x_1 i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @Hom G k C (A (x_1 i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) =>
    @instLawForallHom.{2, 1, 2, 2} (@Obj.Sub G k C (A (x_1 i))) (fun (U : @Obj.Sub G k C (A (x_1 i))) => @Obj.Sub G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@zoneSpace G k C) (@zoneSpace G k C)
      (@Sub.instLawZoneSpace G k C (A (x_1 i))) fun (x : @Obj.Sub G k C (A (x_1 i))) => @Sub.instLawZoneSpace G k C (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) =>
      A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C (A (x_1 i)) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @HX.Obj G k C) => @Hom G k C (A (x_1 i)) x → @Obj.Sub G k C (A (x_1 i)) → @Obj.Sub G k C x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (@Hom G k C (A (x_1 i)) x) (fun (f : @Hom G k C (A (x_1 i)) x) => @Obj.Sub G k C (A (x_1 i)) → @Obj.Sub G k C x) (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)) (@Hom.instLawZoneSpace G k C (A (x_1 i)) x) fun (x_2 : @Hom G k C (A (x_1 i)) x) => @instLawForallHom.{2, 1, 2, 2} (@Obj.Sub G k C (A (x_1 i))) (fun (U : @Obj.Sub G k C (A (x_1 i))) => @Obj.Sub G k C x) (@zoneSpace G k C) (@zoneSpace G k C) (@Sub.instLawZoneSpace G k C (A (x_1 i))) fun (x_3 : @Obj.Sub G k C (A (x_1 i))) => @Sub.instLawZoneSpace G k C x) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C (A (x_1 i))) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @HX.Obj G k C) => {Y : @HX.Obj G k C} → @Hom G k C x Y → @Obj.Sub G k C x → @Obj.Sub G k C Y) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (@HX.Obj G k C) (fun (Y : @HX.Obj G k C) => @Hom G k C x Y → @Obj.Sub G k C x → @Obj.Sub G k C Y) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom.{2, 2} (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (@instLawProdInternalSpaceDynZoneSpace G k C) fun (x_2 : @HX.Obj G k C) => @instLawForallHom.{2, 1, 2, 2} (@Hom G k C x x_2) (fun (f : @Hom G k C x x_2) =>
    @Obj.Sub G k C x → @Obj.Sub G k C x_2) (@zoneSpace G k C) (Space.hom.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)) (@Hom.instLawZoneSpace G k C x x_2) fun (x_3 : @Hom G k C x x_2) => @instLawForallHom.{2, 1, 2, 2} (@Obj.Sub G k C x) (fun (U : @Obj.Sub G k C x) => @Obj.Sub G k C x_2) (@zoneSpace G k C) (@zoneSpace G k C) (@Sub.instLawZoneSpace G k C x) fun (x : @Obj.Sub G k C x) => @Sub.instLawZoneSpace G k C x_2) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.image G k C) (@Hom.legal_image G k C J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => A (x_1 i)) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @instLawProdInternalSpaceDynZoneSpace G k C) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => A) (h J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x_1 i) a_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) (@legal_auto.{2, 2} (@HX.Obj G k C) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (@instLawProdInternalSpaceDynZoneSpace G k C) (@Obj.instAllLegal G k C) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j) J_2)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I ‹Scale.Small.{0} G I› A (x_1 i)) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @Hom G k C (A x) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @Hom.instLawZoneSpace G k C (A x) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => A j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I ‹Scale.Small.{0} G I› A) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I → @HX.Obj G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I → @HX.Obj G k C) => (i : NSA.Obj.El.{0} I) → @Hom G k C (x i) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => x j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (a : NSA.Obj.El.{0} I) => @HX.Obj G k C)
    (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (instLawElInternalSpaceDyn.{0} I) fun (x : NSA.Obj.El.{0} I) =>
      @instLawProdInternalSpaceDynZoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I → @HX.Obj G k C) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{0} I) => @Hom G k C (x i) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => x j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun (x_2 : NSA.Obj.El.{0} I) => @Hom.instLawZoneSpace G k C (x x_2) (@pi G k C I ‹Scale.Small.{0} G I› fun (j : NSA.Obj.El.{0} I) => x j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I ‹Scale.Small.{0} G I›) (@Plot.app.{0, 1, 0, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => Scale.Small.{0} G I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Scale.Small.{0} G I) => (A : NSA.Obj.El.{0} I → @HX.Obj G k C) → (i : NSA.Obj.El.{0} I) → @Hom G k C (A i) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => A j)) (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawTrivialSpaceUnit (Scale.Small.{0} G I)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Scale.Small.{0} G I) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} I → @HX.Obj G k C) (fun (A : NSA.Obj.El.{0} I → @HX.Obj G k C) => (i : NSA.Obj.El.{0} I) → @Hom G k C (A i) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => A j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (a : NSA.Obj.El.{0} I) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (instLawElInternalSpaceDyn.{0} I) fun (x : NSA.Obj.El.{0} I) => @instLawProdInternalSpaceDynZoneSpace G k C) fun (x_2 : NSA.Obj.El.{0} I → @HX.Obj G k C) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{0} I) => @Hom G k C (x_2 i) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => x_2 j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} I) fun (x_3 : NSA.Obj.El.{0} I) => @Hom.instLawZoneSpace G k C (x_2 x_3) (@pi G k C I x fun (j : NSA.Obj.El.{0} I) => x_2 j)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C I) (@Plot.app.{2, 1, 2, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => Obj.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Obj.{0}) =>
    [inst : Scale.Small.{0} G x] → (A : NSA.Obj.El.{0} x → @HX.Obj G k C) → (i : NSA.Obj.El.{0} x) → @Hom G k C (A i) (@pi G k C x inst fun (j : NSA.Obj.El.{0} x) =>
      A j)) (internalSpace.{2} Dyn.{1}) (Space.hom.{0, 2} (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : Obj.{0}) => @instLawForallHom.{0, 1, 0, 2} (Scale.Small.{0} G x) (fun (inst : Scale.Small.{0} G x) => (A : NSA.Obj.El.{0} x → @HX.Obj G k C) → (i : NSA.Obj.El.{0} x) → @Hom G k C (A i) (@pi G k C x inst fun (j : NSA.Obj.El.{0} x) => A j)) (trivialSpace.{0} Unit) (Space.hom.{2, 2} (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C))) (instLawTrivialSpaceUnit (Scale.Small.{0} G x)) fun (x_2 : Scale.Small.{0} G x) => @instLawForallHom.{2, 1, 2, 2} (NSA.Obj.El.{0} x → @HX.Obj G k C) (fun (A : NSA.Obj.El.{0} x → @HX.Obj G k C) => (i : NSA.Obj.El.{0} x) → @Hom G k C (A i) (@pi G k C x x_2 fun (j : NSA.Obj.El.{0} x) => A j)) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C)))) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x) (fun (a : NSA.Obj.El.{0} x) => @HX.Obj G k C) (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (instLawElInternalSpaceDyn.{0} x) fun (x : NSA.Obj.El.{0} x) => @instLawProdInternalSpaceDynZoneSpace G k C) fun (x_3 : NSA.Obj.El.{0} x → @HX.Obj G k C) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x) (fun (i : NSA.Obj.El.{0} x) => @Hom G k C (x_3 i) (@pi G k C x x_2 fun (j : NSA.Obj.El.{0} x) => x_3 j)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} x) fun (x_4 : NSA.Obj.El.{0} x) => @Hom.instLawZoneSpace G k C (x_3 x_4) (@pi G k C x x_2 fun (j : NSA.Obj.El.{0} x) => x_3 j)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @Hom.single G k C) (@Hom.legal_single G k C J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => I) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (@GermKit.U.standard.{2} (Type 1) Type)) (NSA.instAllLegalEl.{1} (@GermKit.U.standard.{2} (Type 1) Type)) I J_2)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => ‹Scale.Small.{0} G I›) (@plot_proof J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => Scale.Small.{0} G I) fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) =>
    ‹Scale.Small.{0} G I›)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => A) (h J_2)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x_1 i) a_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => U (x_1 i) (x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i))) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} J) => @Obj.Sub G k C (A (x_1 i))) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} J) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} J) => @Sub.instLawZoneSpace G k C (A (x_1 i))) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => U (x_1 i)) (@Plot.app.{1, 1, 1, 2} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => NSA.Obj.El.{0} J → @Obj.Sub G k C (A x)) (internalSpace.{1} Dyn.{0}) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{0} I) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{0} I) => @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} J) (fun (a : NSA.Obj.El.{0} J) => @Obj.Sub G k C (A x)) (internalSpace.{1} Dyn.{0}) (@zoneSpace G k C) (instLawElInternalSpaceDyn.{0} J) fun (x_2 : NSA.Obj.El.{0} J) => @Sub.instLawZoneSpace G k C (A x)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => U) (l J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x_1 i) a_1) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => x (@ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i)) (@Plot.app.{4, 0, 4, 1} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} J) (internalSpace.{4} Dyn.{3}) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) (x : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} J) (fun (x_2 : NSA.Obj.El.{3} (Probe.obj J_2)) => x) (@Plot.asLegal.{0, 1} J_1 (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => NSA.Obj.El.{0} J) (internalSpace.{1} Dyn.{0}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_1)) => instLawElInternalSpaceDyn.{0} J) x a J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r i) (@Plot.app.{4, 3, 4, 4} J_2 (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => NSA.Obj.El.{3} (Probe.obj J_1)) (internalSpace.{4} Dyn.{3}) (internalSpace.{4} Dyn.{3}) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_2)) (fun (i x : NSA.Obj.El.{3} (Probe.obj J_2)) => instLawElInternalSpaceDyn.{3} (Probe.obj J_1)) (fun (x : NSA.Obj.El.{3} (Probe.obj J_2)) => @ieval.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r)
    (@legal_ieval_const.{3, 3} (Probe.obj J_2) (Probe.obj J_1) r J_2) (fun (i : NSA.Obj.El.{3} (Probe.obj J_2)) => i) (plot_id J_2)))))
  apply eq_of_forall_ge_iff
  simp (disch := (try unfold autoParam); with_unfolding_all first | assumption | apply p4hU | apply p4hU2 | apply p4hI | apply p4hI3) [Sub.pi_eq_join,Hom.image_join,Sub.join_le_iff]
  intro; exact forall_comm

variable {u : ∀ i, Note p → (A i).Sub}

/-- Stack tables. -/
def put (u : ∀ i, Note p → (A i).Sub) (j) :=
  e.hom.image (Sub.pi fun i => u i j)

variable (lu : Legal u)
include h lu

omit [Big G] in
theorem legal_put : Legal (put e u) := by unfold put; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (pi fun i => A i) J)) (legal_auto V J)) (legal_auto e.hom J)) (Plot.app
  (Plot.app (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (h J)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (lu J_1) a_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))))

theorem write_put (v l) :
    decode (put e u) v l = e.move (Flag.pi (fun i =>
      decode (u i) v l) h (lx := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_decode J) (Plot.app (h J) a :) :) (Plot.app (lu J) a :) :) (legal_auto v J) :) (legal_auto l J) :))) := by
  ext1 t
  have lm (i) : Legal (u i) := by exact fun I_1 => Plot.app (lu I_1) (legal_auto i I_1)
  rw [decode_cut (legal_put h e lu),Iso.cut_move,Flag.cut_pi]
  simp only [decode_cut (lm _),ink]
  split
  · simp only [Flag.cut_zero]
    (split; exacts [of_eq_true (Eq.trans (congrArg (Eq ⊤) (Eq.trans (congrArg (Hom.image e.hom) (Sub.pi_top (id fun I => h I))) (Iso.range_eq e))) (eq_self ⊤)), of_eq_true (Eq.trans (congrArg (Eq ⊥) (Eq.trans (congrArg
       (Hom.image e.hom) Sub.pi_bot) (Hom.image_bot e.hom))) (eq_self ⊥))])
  split
  · exact of_eq_true (Eq.trans (congrArg (Eq ⊤) (Eq.trans (congrArg (Hom.image e.hom) (Sub.pi_top (id fun I => h I))) (Iso.range_eq e))) (eq_self ⊤))
  change _ = e.hom.image _
  refine Eq.mpr
           (id
             (congrArg
               (Eq
                 (Sub.join fun (i : NSA.Obj.El Pitch) =>
                   if t ≤ weight i then put e u (ipair (ipair v l) (ipair i off)) else ⊥))
               (Eq.trans
                 (congrArg (Hom.image e.hom)
                   (pi_join (fun (I : Probe) => h I)
                     (fun (i : NSA.Obj.El I) (j : NSA.Obj.El Pitch) =>
                       if t ≤ weight j then u i (ipair (ipair v l) (ipair j off)) else ⊥)
                     (id fun (I_1 : Probe) =>
                       plot_fun
                         fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I)
                           (a : Plot x) =>
                         plot_fun
                           fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                             (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El Pitch) (a_1 : Plot x_1) =>
                           plot_ite
                             (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                               (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2)
                               (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
                                 (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
                                 (legal_auto
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ)
                                     Transfer.Prog.empty t)
                                   J_1)
                                 (Transfer.Prog.plot_read
                                   ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)
                                   (fun
                                       (ρ :
                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                                     ρ.1.1.2)
                                   (fun
                                       (ρ :
                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                                     ↑ρ.2)
                                   (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
                                     (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => Subtype ρ.2)
                                     (legal_auto
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                         (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop) (IPred (fixed ℝ))
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                           (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
                                         (HFinset.pred (grid receipt).points))
                                       J_1)
                                     a_1))))
                             (Plot.app
                               (Plot.app (lu J_1)
                                 (Plot.app (Plot.asLegal a J_1)
                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                               (Transfer.Prog.plot_read
                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                 (fun
                                     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) =>
                                   ρ.1.1.1.2 × ρ.1.1.2)
                                 (fun
                                     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) =>
                                   (ρ.1.2, ρ.2))
                                 (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                   (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2)
                                   (legal_auto
                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                       (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2)
                                       (ProdObj (Pad p) (Track p))
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                         (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                           (GermKit.U.standard Type) Transfer.Prog.empty
                                           (ProdObj (Pad p) (Track p)))
                                         Slot)
                                       (ipair v l))
                                     J_1)
                                   (Transfer.Prog.plot_read
                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                     (fun
                                         (ρ :
                                           (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) ×
                                             ρ.1.2) =>
                                       ρ.1.1.1.2 × ρ.1.1.2)
                                     (fun
                                         (ρ :
                                           (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) ×
                                             ρ.1.2) =>
                                       (ρ.1.2, ρ.2))
                                     (Transfer.Prog.plot_push
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                       (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2)
                                       (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                         (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2)
                                         (legal_auto
                                           (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                             (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                                             (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                               (GermKit.U.standard Type) Transfer.Prog.empty Pitch)
                                             Bit)
                                           J_1)
                                         a_1)
                                       (legal_auto off J_1))))))
                             (Plot.app (Sub.legal_bot J_1)
                               (Plot.app (h J_1)
                                 (Plot.app (Plot.asLegal a J_1)
                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))
                 (Hom.image_join e.hom
                   (id fun (I_1 : Probe) =>
                     plot_fun
                       fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El Pitch)
                         (a : Plot x) =>
                       Plot.app
                         (Plot.app
                           (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto I J))
                             (plot_proof fun (i : NSA.Obj.El ↑J) => ‹Scale.Small G I›))
                           (h J))
                         (plot_fun
                           fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                             (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El I) (a_1 : Plot x_1) =>
                           plot_ite
                             (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                               (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2)
                               (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
                                 (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
                                 (legal_auto
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ)
                                     Transfer.Prog.empty t)
                                   J_1)
                                 (Transfer.Prog.plot_read
                                   ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2)
                                   (fun
                                       (ρ :
                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                                     ρ.1.1.2)
                                   (fun
                                       (ρ :
                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) =>
                                     ↑ρ.2)
                                   (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
                                     (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => Subtype ρ.2)
                                     (legal_auto
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                         (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop) (IPred (fixed ℝ))
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                           (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
                                         (HFinset.pred (grid receipt).points))
                                       J_1)
                                     (Plot.app (Plot.asLegal a J_1)
                                       (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))
                             (Plot.app (Plot.app (lu J_1) a_1)
                               (Transfer.Prog.plot_read
                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                 (fun
                                     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) =>
                                   ρ.1.1.1.2 × ρ.1.1.2)
                                 (fun
                                     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) =>
                                   (ρ.1.2, ρ.2))
                                 (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                   (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2)
                                   (legal_auto
                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                       (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2)
                                       (ProdObj (Pad p) (Track p))
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                         (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                           (GermKit.U.standard Type) Transfer.Prog.empty
                                           (ProdObj (Pad p) (Track p)))
                                         Slot)
                                       (ipair v l))
                                     J_1)
                                   (Transfer.Prog.plot_read
                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                     (fun
                                         (ρ :
                                           (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) ×
                                             ρ.1.2) =>
                                       ρ.1.1.1.2 × ρ.1.1.2)
                                     (fun
                                         (ρ :
                                           (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) ×
                                             ρ.1.2) =>
                                       (ρ.1.2, ρ.2))
                                     (Transfer.Prog.plot_push
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                       (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2)
                                       (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                         (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2)
                                         (legal_auto
                                           (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                             (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                                             (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                               (GermKit.U.standard Type) Transfer.Prog.empty Pitch)
                                             Bit)
                                           J_1)
                                         (Plot.app (Plot.asLegal a J_1)
                                           (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                       (legal_auto off J_1))))))
                             (Plot.app (Sub.legal_bot J_1) (Plot.app (h J_1) a_1))))))))
           (?_ :
             (Sub.join fun (i : NSA.Obj.El Pitch) =>
                 if t ≤ weight i then put e u (ipair (ipair v l) (ipair i off)) else ⊥) =
               Sub.join fun (i : NSA.Obj.El Pitch) =>
                 Hom.image e.hom
                   (Sub.pi fun (i_1 : NSA.Obj.El I) =>
                     if t ≤ weight i then u i_1 (ipair (ipair v l) (ipair i off)) else ⊥))
  congr 1
  funext i; split
  · rfl
  · exact of_eq_true (Eq.trans (congrArg (Eq ⊥) (Eq.trans (congrArg (Hom.image e.hom) Sub.pi_bot) (Hom.image_bot e.hom))) (eq_self ⊥))

/-- Emit commutes with stacking. -/
theorem emit_put (j) :
    emit (put e u) j = e.hom.image (Sub.pi (fun i => emit (u i) j)) := by
  unfold emit encode
  rw [write_put h e lu,Iso.cut_move,Flag.cut_pi]

theorem report_put (b a g v w) :
    report (decode (put e u)) b a g v w =
      Scale.sum (fun i => report (decode (u i)) b a g v w) := by
  simp only [report,write_put h e lu, hear_move, hear_sum]
  exact reval_comm _ _ (by exact fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J_1) (Plot.app (h J_1) a_2)) (legal_auto b J_1)) (legal_auto (sound G a) J_1))
                             (Plot.app (Plot.app (Plot.app (Plot.app (legal_decode J_1) (Plot.app (h J_1) a_2)) (Plot.app (lu J_1) a_2)) (legal_auto v J_1)) (Transfer.Prog.plot_read
                             ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ =>
                             ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                             (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J_1) (Plot.app (Plot.asLegal a_1 J_1)
                             (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_decode J_1) (Plot.app (h J_1) a_2)) (Plot.app (lu J_1) a_2)) (legal_auto w J_1)) (Plot.app
    (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))

theorem defect_put (b a g v w) :
    defect (decode (put e u)) b a g v w =
      Scale.sum (fun i => defect (decode (u i)) b a g v w) := by
  unfold defect
  rw [report_put h e lu, ← e.dim_eq, dim_pi (hA := by exact fun I => h I) (A:=A)]
  (suffices q0 : ∀ (i : NSA.Obj.El I), report (decode (u i)) b a g v w - Scale.res G (ideal b a v w) * dim (A i) = report (decode (u i)) b a g v w - Scale.res G (ideal b a v w) * dim (A i) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_report p _ qi1 k C q1) (Plot.app (h q1) q3) :); have q5 := (Plot.app (@legal_decode p _ qi1 k C q1) (Plot.app
        (h q1) q3) :); have q6 := (Plot.app (Plot.app q4 (Plot.app q5 (Plot.app (lu q1) q3))) (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b q1) :); have q7 := (Plot.app q6 (@legal_auto _ _ _ (NSA.instAllLegalEl Key) a q1) :);
        have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm (Packet p.I))) g q1 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) v q1 :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) w q1 :);
        (Plot.app (Plot.app (Plot.app q7 q8) q9) q10 :)
      let q12 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q13 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q12 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => report (decode (u i)) b a g v w) q11
      have q14 := @Scale.small_hFinite _ _ qi2
      have q15 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q14)) (@Scale.Small.testable _ _ qi2)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi2)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q14)) _ _) (fun i => report (decode (u i)) b a g v w) q13
      have q23 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El I) (q21 : Plot q20) => Plot.app (@legal_dim G k C q19) (Plot.app (h q19) q21)
      have q24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q12 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => dim (A i)) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q14)) _ _) (fun i => dim (A i)) q24
      have q26 := Sums.mul_left _ (Scale.res G (ideal b a v w)) q25
      have q42 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q29 : Plot q28) => have q30 := (Plot.app (@legal_report p _ qi1 k C q27) (Plot.app (h q27) q29) :); have q31 := (Plot.app (@legal_decode p _ qi1 k C q27)
        (Plot.app (h q27) q29) :); have q32 := (Plot.app q30 (Plot.app q31 (Plot.app (lu q27) q29)) :); have q33 := (Plot.app q32 (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b q27) :); have q34 := (Plot.app q33 (@legal_auto _ _ _
        (NSA.instAllLegalEl Key) a q27) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm (Packet p.I))) g q27 :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) v q27 :); have q37 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (Pad p)) w q27 :); have q38 := (Plot.app (@Scale.legal_sub G q27) (Plot.app (Plot.app (Plot.app q34 q35) q36) q37) :); have q39 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G (ideal b a v w)) q27 :);
        have q40 := (Plot.app (@legal_dim G k C q27) (Plot.app (h q27) q29) :); have q41 := (Plot.app (Plot.app (@Scale.legal_mul G q27) q39) q40 :); (Plot.app q38 q41 :)
      have q43 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q12 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => report (decode (u i)) b a g v w - Scale.res G
        (ideal b a v w) * dim (A i)) q42
      have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q14)) _ _) (fun i => report (decode (u i)) b a g v w - Scale.res G (ideal b a v w) * dim
        (A i)) q43
      have q45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount I (@HFinset.univ I q14))
      have q46 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ q18 q26) q44 True.intro q0))
  intro; rfl

theorem charge_put (b a g v w) :
    charge (decode (put e u)) b a g v w ≤
      Scale.sum (fun i => charge (decode (u i)) b a g v w) := by
  simp only [charge,defect_put h e lu]
  rw [← e.dim_eq, dim_pi (hA := by exact fun I => h I) (A:=A)]
  split
  · rcases abs_cases (Scale.sum (fun i => defect (decode (u i)) b a g v w)) with q | q <;>
      rw [q.1] <;> (first
                    | (suffices qqq0 : ∀ (i : NSA.Obj.El I), Scale.res G price * defect (decode (u i)) b a g v w - dim (A i) ≤ Scale.res G price * |defect (decode (u i)) b a g v w| - dim (A i) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 qqi2 _
                          have qq12 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (Plot.app (@legal_defect p _ qqi1 k C qq1) (Plot.app (h qq1) qq3) :); have qq5 := (Plot.app
                            (@legal_decode p _ qqi1 k C qq1) (Plot.app (h qq1) qq3) :); have qq6 := (Plot.app qq4 (Plot.app qq5 (Plot.app (lu qq1) qq3)) :); have qq7 := (Plot.app qq6 (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b qq1) :);
                            have qq8 := (Plot.app qq7 (@legal_auto _ _ _ (NSA.instAllLegalEl Key) a qq1) :); have qq9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm (Packet p.I))) g qq1 :); have qq10 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (Pad p)) v qq1 :); have qq11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) w qq1 :); (Plot.app (Plot.app (Plot.app qq8 qq9) qq10) qq11 :)
                          let qq13 : (Space.{1}) := Space.witness (internalSpace Dyn)
                          have qq14 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => defect (decode (u i)) b a g v w) qq12
                          have qq15 := @Scale.small_hFinite _ _ qqi2
                          have qq16 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I qq15)) (@Scale.Small.testable _ _ qqi2)
                          have qq17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq16
                          have qq18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi2)
                          have qq19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq15)) _ _) (fun i => defect (decode (u i)) b a g v w) qq14
                          have qq24 := fun (qq20 : Probe) (qq21 : NSA.Obj.El qq20.obj → NSA.Obj.El I) (qq22 : Plot qq21) => Plot.app (@legal_dim G k C qq20) (Plot.app (h qq20) qq22)
                          have qq25 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => dim (A i)) qq24
                          have qq26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq15)) _ _) (fun i => dim (A i)) qq25
                          have qq27 := Sums.sub _ (Sums.mul_left _ (Scale.res G price) qq19) qq26
                          have qq45 := fun (qq28 : Probe) (qq29 : NSA.Obj.El qq28.obj → NSA.Obj.El I) (qq30 : Plot qq29) => have qq31 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G price) qq28 :); have qq32 := (Plot.app
                            (@legal_defect p _ qqi1 k C qq28) (Plot.app (h qq28) qq30) :); have qq33 := (Plot.app (@legal_decode p _ qqi1 k C qq28) (Plot.app (h qq28) qq30) :); have qq34 := (Plot.app qq32 (Plot.app qq33 (Plot.app
                            (lu qq28) qq30)) :); have qq35 := (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b qq28 :); have qq36 := (@legal_auto _ _ _ (NSA.instAllLegalEl Key) a qq28 :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HPerm (Packet p.I))) g qq28 :); have qq38 := (Plot.app (Plot.app (Plot.app qq34 qq35) qq36) qq37 :); have qq39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) v qq28 :); have qq40 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (Pad p)) w qq28 :); have qq41 := (Plot.app (@Scale.legal_abs G qq28) (Plot.app (Plot.app qq38 qq39) qq40) :); have qq42 := (Plot.app (Plot.app (@Scale.legal_mul G qq28) qq31) qq41 :);
                            have qq43 := (Plot.app (@legal_dim G k C qq28) (Plot.app (h qq28) qq30) :); (Plot.app (Plot.app (@Scale.legal_sub G qq28) qq42) qq43 :)
                          have qq46 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.res G price * |defect (decode
                            (u i)) b a g v w| - dim (A i)) qq45
                          have qq47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq15)) _ _) (fun i => Scale.res G price * |defect (decode
                            (u i)) b a g v w| - dim (A i)) qq46
                          have qq48 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq17 qq18 _ (@instSupportCount I (@HFinset.univ I qq15))
                          have qq49 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ qq27 qq47 True.intro qqq0))
                    | (suffices qqq0 : ∀ (i : NSA.Obj.El I), Scale.res G price * -defect (decode (u i)) b a g v w - dim (A i) ≤ Scale.res G price * |defect (decode (u i)) b a g v w| - dim (A i) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 qqi2 _
                          have qq12 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El I) (qq3 : Plot qq2) => have qq4 := (Plot.app (@legal_defect p _ qqi1 k C qq1) (Plot.app (h qq1) qq3) :); have qq5 := (Plot.app
                            (@legal_decode p _ qqi1 k C qq1) (Plot.app (h qq1) qq3) :); have qq6 := (Plot.app qq4 (Plot.app qq5 (Plot.app (lu qq1) qq3)) :); have qq7 := (Plot.app qq6 (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b qq1) :);
                            have qq8 := (Plot.app qq7 (@legal_auto _ _ _ (NSA.instAllLegalEl Key) a qq1) :); have qq9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm (Packet p.I))) g qq1 :); have qq10 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (Pad p)) v qq1 :); have qq11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) w qq1 :); (Plot.app (Plot.app (Plot.app qq8 qq9) qq10) qq11 :)
                          let qq13 : (Space.{1}) := Space.witness (internalSpace Dyn)
                          have qq14 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => defect (decode (u i)) b a g v w) qq12
                          have qq15 := @Scale.small_hFinite _ _ qqi2
                          have qq16 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I qq15)) (@Scale.Small.testable _ _ qqi2)
                          have qq17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq16
                          have qq18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi2)
                          have qq19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq15)) _ _) (fun i => defect (decode (u i)) b a g v w) qq14
                          have qq20 := Sums.mul_left _ (Scale.res G price) (Sums.neg _ qq19)
                          have qq25 := fun (qq21 : Probe) (qq22 : NSA.Obj.El qq21.obj → NSA.Obj.El I) (qq23 : Plot qq22) => Plot.app (@legal_dim G k C qq21) (Plot.app (h qq21) qq23)
                          have qq26 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => dim (A i)) qq25
                          have qq27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq15)) _ _) (fun i => dim (A i)) qq26
                          have qq45 := fun (qq28 : Probe) (qq29 : NSA.Obj.El qq28.obj → NSA.Obj.El I) (qq30 : Plot qq29) => have qq31 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G price) qq28 :); have qq32 := (Plot.app
                            (@legal_defect p _ qqi1 k C qq28) (Plot.app (h qq28) qq30) :); have qq33 := (Plot.app (@legal_decode p _ qqi1 k C qq28) (Plot.app (h qq28) qq30) :); have qq34 := (Plot.app qq32 (Plot.app qq33 (Plot.app
                            (lu qq28) qq30)) :); have qq35 := (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b qq28 :); have qq36 := (@legal_auto _ _ _ (NSA.instAllLegalEl Key) a qq28 :); have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HPerm (Packet p.I))) g qq28 :); have qq38 := (Plot.app (Plot.app (Plot.app qq34 qq35) qq36) qq37 :); have qq39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Pad p)) v qq28 :); have qq40 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (Pad p)) w qq28 :); have qq41 := (Plot.app (@Scale.legal_abs G qq28) (Plot.app (Plot.app qq38 qq39) qq40) :); have qq42 := (Plot.app (Plot.app (@Scale.legal_mul G qq28) qq31) qq41 :);
                            have qq43 := (Plot.app (@legal_dim G k C qq28) (Plot.app (h qq28) qq30) :); (Plot.app (Plot.app (@Scale.legal_sub G qq28) qq42) qq43 :)
                          have qq46 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) qq13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.res G price * |defect (decode
                            (u i)) b a g v w| - dim (A i)) qq45
                          have qq47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I qq15)) _ _) (fun i => Scale.res G price * |defect (decode
                            (u i)) b a g v w| - dim (A i)) qq46
                          have qq48 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq17 qq18 _ (@instSupportCount I (@HFinset.univ I qq15))
                          have qq49 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.sub _ qq20 qq27) qq47 True.intro qqq0))) <;> intro i <;>
      exact sub_le_sub (mul_le_mul_of_nonneg_left (by (first
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qqi1 _ _
                                                          have qq2 := @Scale.instIsStrictOrderedRingR G
                                                          have qq3 := @Cash.Rules.abs_rule (Scale.R G) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq2 }) (defect (decode (u i)) b a g v w)
                                                          have qq7 := fun (qq1 : ¬defect (decode (u i)) b a g v w ≤ |defect (decode (u i)) b a g v w|) =>
                                                            have qq4 : ((defect (decode (u i)) b a g v w) : (Scale.R G)) ≤ (|defect (decode (u i)) b a g v w|) := ((And.left (And.right qq3)) :);
                                                            have qq5 : ((|defect (decode (u i)) b a g v w|) : (Scale.R G)) < (defect (decode (u i)) b a g v w) := ((not_le.mp qq1) :);
                                                            (lt_irrefl _ (by linear_combination qq4 + qq5 : (0 : (Scale.R G)) < 0) :)
                                                          exact Classical.byContradiction qq7)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qqi1 _ _
                                                          have qq2 := @Scale.instIsStrictOrderedRingR G
                                                          have qq3 := @Cash.Rules.abs_rule (Scale.R G) ({ f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq2 }) (defect (decode (u i)) b a g v w)
                                                          have qq7 := fun (qq1 : ¬-defect (decode (u i)) b a g v w ≤ |defect (decode (u i)) b a g v w|) =>
                                                            have qq4 : ((-defect (decode (u i)) b a g v w) : (Scale.R G)) ≤ (|defect (decode (u i)) b a g v w|) := ((And.left (And.right (And.right qq3))) :);
                                                            have qq5 : ((|defect (decode (u i)) b a g v w|) : (Scale.R G)) < (-defect (decode (u i)) b a g v w) := ((not_le.mp qq1) :);
                                                            (lt_irrefl _ (by linear_combination qq4 + qq5 : (0 : (Scale.R G)) < 0) :)
                                                          exact Classical.byContradiction qq7))) (by (first
                                                                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                                                                         rename_i qqi1 _ _
                                                                                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                                         let qq5 := Q 502925000
                                                                                                         let qq6 := Tropic.Step.one qq4
                                                                                                         let qq8 := Slack 600000000
                                                                                                         let qq9 := Tropic.Step.zero qq4
                                                                                                         have qq11 := fun (qq7 : Tropic.Good qq4 false false qq8) => @Iff.mp (0 < qq8) (¬Tropic.Good qq4 true true qq8)
                                                                                                           (Tropic.Op.ltNot qq4 qq9 qq8) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero qq4 qq8 true qq7)
                                                                                                         have qq12 := Tropic.Step.cmp_link qq4 (Scale.v G) qq8 qq6 (@tall _ qqi1) qq11
                                                                                                         have qq13 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 3 (Tropic.Step.cost qq4 qq5) 7 rfl rfl
                                                                                                         have qq14 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Scale.v G) qq5) (Q 509999999))
                                                                                                         have qq15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq14)
                                                                                                         have qq18 := fun (qq16 : Tropic.Good qq4 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq4 true true qq5)
                                                                                                           (Tropic.Op.ltNot qq4 qq9 qq5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq4 qq5 true qq16)
                                                                                                         let qq19 := Tropic.Step.two qq4
                                                                                                         have qq20 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 2 qq5 7 rfl rfl
                                                                                                         have qq21 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Scale.v G) qq5) (Q 509999999))
                                                                                                         have qq22 := Tropic.Mag.weak _ _ _ qq19 _ _ qq20 _ _ qq13 (Tropic.Step.cost_lb qq4 qq5) qq18 qq21
                                                                                                         have qq23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq13 qq15) _ qq22
                                                                                                         have qq24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 1 qq6 7 rfl rfl))) _ qq23
                                                                                                         have qq26 := @Nat.le_of_ble_eq_true (Nat.succ 502925000) 509999999 rfl
                                                                                                         have qq27 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 (Q 509999999) qq6) (@Iff.refl _) (Q_gap qq26)
                                                                                                         have qq28 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 4 (Q 509999999) 7 rfl rfl
                                                                                                         have qq29 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 5 (Tropic.Step.cost qq4 (Q 509999999)) 7 rfl rfl
                                                                                                         have qq30 := Tropic.Mag.weak _ _ _ qq19 _ _ qq28 _ _ qq29 (Tropic.Step.cost_lb qq4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ qq27) qq21
                                                                                                         have qq31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 7 rfl rfl)
                                                                                                           (@Tropic.Mag.rightMark qq4 _ _ _ qq14)) _ qq30
                                                                                                         have qq32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 1 qq6 7 rfl rfl))) _ qq31
                                                                                                         have qq33 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 1 qq6 7 rfl rfl
                                                                                                         have qq34 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                              price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h =>
                                                                                                                                              Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Q 509999999) fun h =>
                                                                                                           Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val (Scale.res G price))) }) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))))) 7 rfl rfl
                                                                                                         have qq35 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq28 qq27 qq12 _ qq32 qq34
                                                                                                         have qq36 := @Iff.mp _ (¬Tropic.Cmp qq4 (Q 509999999) qq8 qq6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                                                         have qq37 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ (@Tropic.spot_intro qq4 _ 6 qq8 7 rfl rfl) qq36 qq12 _
                                                                                                           (@Tropic.Mag.weak qq4 _ _ _ qq8 _ (@Tropic.spot_intro qq4 _ 6 qq8 7 rfl rfl) qq6 _ qq33 (@tall _ qqi1) qq11
                                                                                                           (@Tropic.Mag.leftMark qq4 _ _ qq5 (Tropic.Mag.leftMark _ _ _ _ qq14))) (@Tropic.checked qq4 _ _ 7 rfl rfl)
                                                                                                         have qq39 := fun (qq2 : ¬Tropic.Cmp qq4 (Scale.v G) qq5 qq6) => have qq25 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 1 qq6 7 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 2 qq5 7 rfl rfl) qq2 qq12 _ qq24
                                                                                                           (@Tropic.checked qq4 _ _ 7 rfl rfl) :); have qq38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq25 qq35) qq37 :);
                                                                                                           (Tropic.Mag.finish _ _ qq38 :)
                                                                                                         have qq40 := Tropic.Op.impApp _ _ (@Scale.res_approx G price) (Classical.byContradiction qq39)
                                                                                                         have qq41 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq6 (price - Scale.R.val (Scale.res G price))) (@Iff.refl _) qq40
                                                                                                         have qq45 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 7 (Scale.R.val (Scale.res G price)) 7 rfl rfl
                                                                                                         have qq47 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 0 (price - Scale.R.val (Scale.res G price)) 7 rfl rfl
                                                                                                         have qq53 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ qq33 _ _ qq20 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) qq12
                                                                                                         have qq55 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                              price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h =>
                                                                                                                                              Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Q 509999999) fun h =>
                                                                                                           Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val (Scale.res G price))) }) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                                                         have qq57 := fun (qq1 : ¬0 ≤ Scale.res G price) => have qq44 := (fun (qq43 : Tropic.Good qq4 true false (Scale.R.val
                                                                                                           (Scale.res G price))) => qq1 (@Iff.mpr _ _ (@RTrop.le G _ _) qq43) :); have qq46 := (Tropic.Lin.ofGood _ _ true qq5 true _ _ qq45
                                                                                                           (Tropic.Step.sign_cover _ _ qq44) :); have qq51 := (fun (qq42 : ¬Tropic.Promo qq4 true qq5 (price - Scale.R.val
                                                                                                           (Scale.res G price))) => have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) qq46
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq47 qq42) :);
                                                                                                           have qq49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 _ _ qq5 _ (@Tropic.Lin.radd qq4 _ _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 7 _ 7 rfl rfl) qq5 _ qq20
                                                                                                           (@Tropic.Op.subRow qq4 qq5 _))) _ qq48 :); (Tropic.Lin.finish qq4
                                                                                                           ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => price - Scale.R.val (Scale.res G price))
                                                                                                                fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h => Tropic.Step.cost qq4 qq5)) (Tropic.fork qq4 5 (Tropic.fork qq4 4
                                                                                                           (fun h => Q 509999999) fun h => Tropic.Step.cost qq4 (Q 509999999)) (Tropic.fork qq4 6 (fun h => qq8) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 7 2)) qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) qq49 0
                                                                                                           (@Tropic.checked qq4 _ _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 qq9 qq5) (@And.left _ _ (@Q_large _))) :) :);
                                                                                                           have qq52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq51) :); have qq54 := (Tropic.Mag.plus _ _ _ _ qq53 _
                                                                                                           (@Tropic.Mag.weak qq4 _ _ qq19 qq5 _ qq20 _ _ qq47 qq52 qq18 (@Tropic.Mag.twoMark qq4 _)) :);
                                                                                                           have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq47 _ _ qq33 qq41 (Tropic.Step.cmp_link _ qq19 _ _ qq52 qq18) _ qq54 qq55 :);
                                                                                                           (Tropic.Mag.finish _ _ qq56 :)
                                                                                                         exact Classical.byContradiction qq57)
                                                                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                                                                         rename_i qqi1 _ _
                                                                                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                                         let qq5 := Q 502925000
                                                                                                         let qq6 := Tropic.Step.one qq4
                                                                                                         let qq8 := Slack 600000000
                                                                                                         let qq9 := Tropic.Step.zero qq4
                                                                                                         have qq11 := fun (qq7 : Tropic.Good qq4 false false qq8) => @Iff.mp (0 < qq8) (¬Tropic.Good qq4 true true qq8)
                                                                                                           (Tropic.Op.ltNot qq4 qq9 qq8) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero qq4 qq8 true qq7)
                                                                                                         have qq12 := Tropic.Step.cmp_link qq4 (Scale.v G) qq8 qq6 (@tall _ qqi1) qq11
                                                                                                         have qq13 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) 4
                                                                                                           (Tropic.Step.cost qq4 (Q 509999999)) 7 rfl rfl
                                                                                                         have qq14 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 (Q 509999999)) (Scale.v G))
                                                                                                         have qq15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq14)
                                                                                                         have qq16 := @Nat.le_of_ble_eq_true (Nat.succ 502925000) 509999999 rfl
                                                                                                         have qq17 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 (Q 509999999) qq6) (@Iff.refl _) (Q_gap qq16)
                                                                                                         let qq18 := Tropic.Step.two qq4
                                                                                                         have qq19 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) 3
                                                                                                           (Q 509999999) 7 rfl rfl
                                                                                                         have qq20 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 (Q 509999999)) (Scale.v G))
                                                                                                         have qq21 := Tropic.Mag.weak _ _ _ qq18 _ _ qq19 _ _ qq13 (Tropic.Step.cost_lb qq4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ qq17) qq20
                                                                                                         have qq22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq13 qq15) _ qq21
                                                                                                         have qq23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 1 qq6 7 rfl rfl))) _ qq22
                                                                                                         have qq24 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 1 qq6 7 rfl rfl
                                                                                                         have qq25 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                              price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h =>
                                                                                                                                              Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 (Q 509999999))
                                                                                                           fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                                                                                         have qq26 := Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq19 qq17 qq12 _ qq23 qq25
                                                                                                         have qq27 := @Iff.mp _ (¬Tropic.Cmp qq4 (Q 509999999) qq8 qq6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                                                         have qq28 := Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ (@Tropic.spot_intro qq4 _ 5 qq8 7 rfl rfl) qq27 qq12 _
                                                                                                           (@Tropic.Mag.weak qq4 _ _ _ qq8 _ (@Tropic.spot_intro qq4 _ 5 qq8 7 rfl rfl) qq6 _ qq24 (@tall _ qqi1) qq11
                                                                                                           (@Tropic.Mag.rightMark qq4 _ _ _ qq14)) (@Tropic.checked qq4 _ _ 7 rfl rfl)
                                                                                                         have qq31 := fun (qq29 : Tropic.Good qq4 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq4 true true qq5)
                                                                                                           (Tropic.Op.ltNot qq4 qq9 qq5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq4 qq5 true qq29)
                                                                                                         have qq32 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) 2 qq5 7 rfl rfl
                                                                                                         have qq33 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) 6
                                                                                                           (Tropic.Step.cost qq4 qq5) 7 rfl rfl
                                                                                                         have qq34 := Tropic.Mag.weak _ _ _ qq18 _ _ qq32 _ _ qq33 (Tropic.Step.cost_lb qq4 qq5) qq31 qq20
                                                                                                         have qq35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq5 _ (@Tropic.spot_intro qq4 _ 6 _ 7 rfl rfl)
                                                                                                           (@Tropic.Mag.leftMark qq4 _ qq5 _ (Tropic.Mag.leftMark _ _ _ _ qq14))) _ qq34
                                                                                                         have qq36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq24)) _ qq35
                                                                                                         have qq39 := fun (qq2 : ¬Tropic.Cmp qq4 (Scale.v G) qq5 qq6) => have qq37 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 2 qq5 7 rfl rfl) qq2 qq12 _ qq36 (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                                                                           have qq38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq26 qq28) qq37 :); (Tropic.Mag.finish _ _ qq38 :)
                                                                                                         have qq40 := Tropic.Op.impApp _ _ (@Scale.res_approx G price) (Classical.byContradiction qq39)
                                                                                                         have qq41 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq6 (price - Scale.R.val (Scale.res G price))) (@Iff.refl _) qq40
                                                                                                         have qq45 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) 7
                                                                                                           (Scale.R.val (Scale.res G price)) 7 rfl rfl
                                                                                                         have qq47 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                                 price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5)
                                                                                                                                                 fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4
                                                                                                           (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) 0
                                                                                                           (price - Scale.R.val (Scale.res G price)) 7 rfl rfl
                                                                                                         have qq53 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ qq24 _ _ qq32 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) qq12
                                                                                                         have qq55 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h =>
                                                                                                                                              price - Scale.R.val (Scale.res G price)) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h =>
                                                                                                                                              Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 (Q 509999999))
                                                                                                           fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val (Scale.res G price))) }) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                                                         have qq57 := fun (qq1 : ¬0 ≤ Scale.res G price) => have qq44 := (fun (qq43 : Tropic.Good qq4 true false (Scale.R.val
                                                                                                           (Scale.res G price))) => qq1 (@Iff.mpr _ _ (@RTrop.le G _ _) qq43) :); have qq46 := (Tropic.Lin.ofGood _ _ true qq5 true _ _ qq45
                                                                                                           (Tropic.Step.sign_cover _ _ qq44) :); have qq51 := (fun (qq42 : ¬Tropic.Promo qq4 true qq5 (price - Scale.R.val
                                                                                                           (Scale.res G price))) => have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) qq46
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq47 qq42) :);
                                                                                                           have qq49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 _ _ qq5 _ (@Tropic.Lin.radd qq4 _ _ _
                                                                                                           (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 7 _ 7 rfl rfl) qq5 _ qq32
                                                                                                           (@Tropic.Op.subRow qq4 qq5 _))) _ qq48 :); (Tropic.Lin.finish qq4
                                                                                                           ({ base := 7, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => price - Scale.R.val (Scale.res G price))
                                                                                                                fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h => Q 509999999)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h =>
                                                                                                           Tropic.Step.cost qq4 (Q 509999999)) fun h => qq8) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 qq5) fun h => Scale.R.val
                                                                                                           (Scale.res G price))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 7 2)) qq32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) qq49 0
                                                                                                           (@Tropic.checked qq4 _ _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 qq9 qq5) (@And.left _ _ (@Q_large _))) :) :);
                                                                                                           have qq52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq51) :); have qq54 := (Tropic.Mag.plus _ _ _ _ qq53 _
                                                                                                           (@Tropic.Mag.weak qq4 _ _ qq18 qq5 _ qq32 _ _ qq47 qq52 qq31 (@Tropic.Mag.twoMark qq4 _)) :);
                                                                                                           have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq47 _ _ qq24 qq41 (Tropic.Step.cmp_link _ qq18 _ _ qq52 qq31) _ qq54 qq55 :);
                                                                                                           (Tropic.Mag.finish _ _ qq56 :)
                                                                                                         exact Classical.byContradiction qq57)))) le_rfl
  · simp only [mul_zero,zero_sub]; (suffices q0 : ∀ (i : NSA.Obj.El I), @LE.le (Scale.R G) _ (-dim (A i)) (@Neg.neg (Scale.R G) Scale.instFieldR.toDivisionRing.toAddGroupWithOne.toAddGroup.toNeg (dim (A i))) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => Plot.app (@legal_dim G k C q1) (Plot.app (h q1) q3)
                                       have q6 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                         (fun i => dim (A i)) q5
                                       have q7 := @Scale.small_hFinite _ _ qi1
                                       have q8 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q7)) (@Scale.Small.testable _ _ qi1)
                                       have q9 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q8
                                       have q10 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
                                       have q11 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q7)) _ _) (fun i => dim (A i)) q6
                                       have q16 := fun (q12 : Probe) (q13 : NSA.Obj.El q12.obj → NSA.Obj.El I) (q14 : Plot q13) => have q15 := (Plot.app (@legal_dim G k C q12) (Plot.app (h q12) q14) :);
                                         (Plot.app (@Scale.legal_neg G q12) q15 :)
                                       have q17 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                         (fun i => -dim (A i)) q16
                                       have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q7)) _ _) (fun i => -dim (A i)) q17
                                       have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q9 q10 _ (@instSupportCount I (@HFinset.univ I q7))
                                       have q20 := @Scale.instIsStrictOrderedRingR G
                                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.neg _ q11) q18 True.intro q0)); intro; exact le_rfl

/-- Penalty subadditive. -/
theorem fine_put :
    fine (decode (put e u)) ≤ Scale.sum (fun i => fine (decode (u i))) := by
  have l := legal_put h e lu
  refine fine_le (by exact fun I_1 => Plot.app (Plot.app (legal_decode I_1) (legal_auto V I_1)) (l I_1)) (fun t => le_trans ?_ (show
    Scale.sum (fun i => test (decode (u i)) t) ≤ _ from ?_))
  · exact charge_put h e lu ..
  · (suffices q0 : ∀ (i : NSA.Obj.El I), test (decode (u i)) t ≤ fine (decode (u i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_test p _ qi1 k C q1) (Plot.app (h q1) q3) :); have q5 := (Plot.app (@legal_decode p _ qi1 k C q1) (Plot.app
          (h q1) q3) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Trial p)) t q1 :); (Plot.app (Plot.app q4 (Plot.app q5 (Plot.app (lu q1) q3))) q6 :)
        have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => test (decode (u i)) t) q8
        have q10 := @Scale.small_hFinite _ _ qi2
        have q11 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q10)) (@Scale.Small.testable _ _ qi2)
        have q12 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q11
        have q13 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi2)
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q10)) _ _) (fun i => test (decode (u i)) t) q9
        have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (Plot.app (@legal_fine p _ qi1 k C q15) (Plot.app (h q15) q17) :); have q19 := (Plot.app (@legal_decode p _ qi1 k C q15)
          (Plot.app (h q15) q17) :); (Plot.app q18 (Plot.app q19 (Plot.app (lu q15) q17)) :)
        have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fine (decode (u i))) q21
        have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q10)) _ _) (fun i => fine (decode (u i))) q22
        have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportCount I (@HFinset.univ I q10))
        have q25 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false
          (Attains.instAscendLe Scale.sum false) _ _ _ _ q14 q23 True.intro q0)); intro; exact test_le (by (rename_i p4_1 p4_2 p4_3; exact fun I_1 => Plot.app (Plot.app (legal_decode I_1) (legal_auto (A p4_3) I_1)) (Plot.app (lu I_1) (legal_auto p4_3 I_1)))) _
