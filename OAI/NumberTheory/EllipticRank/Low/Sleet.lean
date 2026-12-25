-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Glaze
public import OAI.NumberTheory.EllipticRank.Low.Direct

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

abbrev room (a : b.W) : Band b.Q.C (core a) :=
  ⟨(bay a).num,(bay a).den,(bay a).le⟩

abbrev bake (p : b.P) {A : b.K.Wire} (X : Band b.Q.C A) : Band b.Q.H A :=
  ⟨_,_,b.Q.red_mono p X.le⟩

theorem n_prod (a c : b.W) :
    (b.room (Knobs.prod a c)).n = (b.room a).n.prod (b.room c).n :=
  prod_edge ..

theorem d_prod (a c : b.W) :
    (b.room (Knobs.prod a c)).d = (b.room a).d.prod (b.room c).d :=
  prod_edge ..

variable {U : b.Q.C.Zone (core a)} {V : b.Q.C.Zone (core c)}

def white (U : b.Q.C.Zone (core a)) : Film b.cold a :=
  ⟨fun _ => (bay a).hull U,by exact fun I => plot_fun fun J r x a_1 => legal_auto (hull (bay a) U) J⟩

theorem legal_white : Legal (@white b) := by unfold white; exact fun (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => W b) (fun (i : NSA.Obj.El ↑I) (x : W b) => b.Q.C.Zone (core x) → Film (cold b) x) (internalSpace Dyn)
                                               (Space.hom b.Q.C.zoneSpace (Hall.filmSpace (cold b))) (fun (i : NSA.Obj.El ↑I) => instLawInternalSpaceDyn) (fun (i : NSA.Obj.El ↑I) (x : W b) => instLawForallHom) (fun
                                               (i : NSA.Obj.El ↑I) {a : W b} (U : b.Q.C.Zone (core a)) => { still := fun (x : NSA.Obj.El (cold b).J) => hull (bay a) U, legal_still := (fun (b : Booth) {a : W b} (U : b.Q.C.Zone (core a))
                                                                                                              (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El
                                                                                                              (cold b).J) => Obj.Sub (bay a)) (internalSpace Dyn) (cold b).B.zoneSpace (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn
                                                                                                              (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El
                                                                                                              (cold b).J) => hull (bay a) U) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (cold b).J)
                                                                                                              (a_1 : Plot x) => @legal_auto (Obj.Sub (bay a)) (reel b).C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal (hull
                                                                                                              (bay a) U) J) b U }) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → W b) (a : Plot x) => @plot_fun J (fun
                                               (i : NSA.Obj.El ↑J) => b.Q.C.Zone (core (x i))) (fun (i : NSA.Obj.El ↑J) (x_1 : b.Q.C.Zone (core (x i))) => Film (cold b) (x i)) b.Q.C.zoneSpace (Hall.filmSpace (cold b)) (fun
                                               (i : NSA.Obj.El ↑J) => b.Q.C.zoneLaw (core (x i))) (fun (i : NSA.Obj.El ↑J) (x_1 : b.Q.C.Zone (core (x i))) => Film.instLawFilmSpace) (fun (i : NSA.Obj.El ↑J) (U : b.Q.C.Zone (core (x i))) =>
                                               { still := fun (x_1 : NSA.Obj.El (cold b).J) => hull (bay (x i)) U, legal_still := (fun (b : Booth) {a : W b} (U : b.Q.C.Zone (core a)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) =>
                                                   NSA.Obj.El (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Obj.Sub (bay a)) (internalSpace Dyn) (cold b).B.zoneSpace (fun (i : NSA.Obj.El ↑I) =>
                                                   instLawElInternalSpaceDyn (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => hull (bay a) U)
                                                   fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (cold b).J) (a_1 : Plot x) => @legal_auto (Obj.Sub (bay a))
                                                   (reel b).C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal (hull (bay a) U) J) b U }) fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → b.Q.C.Zone (core (x
                                               (ieval r j)))) (a_1 : Plot x_1) =>
                                                        (@Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => Legal fun (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i)) (fun (i : NSA.Obj.El ↑J_1) (x_2 : Legal fun
                                                           (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i)) => Film (cold b) (x (ieval r i))) (trivialSpace Unit) (Hall.filmSpace (cold b)) (fun (i : NSA.Obj.El ↑J_1) =>
                                                           instLawTrivialSpaceUnit (Legal fun (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i))) (fun (i : NSA.Obj.El ↑J_1) (x_2 : Legal fun (x_2 : NSA.Obj.El (cold b).J) =>
                                                           hull (bay (x (ieval r i))) (x_1 i)) => Film.instLawFilmSpace) (fun (i : NSA.Obj.El ↑J_1) => Film.mk fun (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i))
                                                           (@Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => (j : NSA.Obj.El (cold b).J) → Obj.Sub (Hall.room (cold b) (x (ieval r i)) j)) (fun (i : NSA.Obj.El ↑J_1) (x_2 : (j : NSA.Obj.El
                                                          (cold b).J) → Obj.Sub (Hall.room (cold b) (x (ieval r i)) j)) => Legal x_2 → Film (cold b) (x (ieval r i))) (Space.hom (internalSpace Dyn) (cold b).B.zoneSpace) (Space.hom
                                                          (trivialSpace Unit) (Hall.filmSpace (cold b))) (fun (i : NSA.Obj.El ↑J_1) => instLawForallHom) (fun (i : NSA.Obj.El ↑J_1) (x_2 : (j : NSA.Obj.El (cold b).J) → Obj.Sub (Hall.room
                                                          (cold b) (x (ieval r i)) j)) => instLawForallHom) (fun (i : NSA.Obj.El ↑J_1) => Film.mk) (@Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => (Reel.sig (reel b)).Wire) (fun
                                                          (i : NSA.Obj.El ↑J_1) (x : (Reel.sig (reel b)).Wire) => (still : (j : NSA.Obj.El (cold b).J) → Obj.Sub (Hall.room (cold b) x j)) → Legal still → Film (cold b) x) (internalSpace Dyn)
                                                          (Space.hom (Space.hom (internalSpace Dyn) (cold b).B.zoneSpace) (Space.hom (trivialSpace Unit) (Hall.filmSpace (cold b)))) (fun (i : NSA.Obj.El ↑J_1) => instLawInternalSpaceDyn) (fun
                                                          (i : NSA.Obj.El ↑J_1) (x : (Reel.sig (reel b)).Wire) => instLawForallHom) (fun (x : NSA.Obj.El ↑J_1) => @Film.mk (reel b) (cold b)) (Film.legal_mk J_1) (fun (i : NSA.Obj.El ↑J_1) =>
                                                          x (ieval r i)) (@Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (fun (i : NSA.Obj.El ↑J_1) (x : NSA.Obj.El ↑J) => W b) (internalSpace Dyn) (internalSpace Dyn) (fun
                                                          (i : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J) (fun (i : NSA.Obj.El ↑J_1) (x : NSA.Obj.El ↑J) => instLawInternalSpaceDyn) (fun (x_2 : NSA.Obj.El ↑J_1) => x) (@Plot.asLegal J
                                                          (fun (i : NSA.Obj.El ↑J) => W b) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J) => instLawInternalSpaceDyn) x a J_1) (fun (i : NSA.Obj.El ↑J_1) => ieval r i) (@Plot.app J_1 (fun
                                                          (i : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J_1) (fun (i x : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_1) =>
                                                          instLawElInternalSpaceDyn ↑J_1) (fun (i x : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J) (fun (x : NSA.Obj.El ↑J_1) => ieval r) (legal_ieval_const r J_1) (fun
                                                          (i : NSA.Obj.El ↑J_1) => i) (plot_id J_1) :) :) :) (fun (i : NSA.Obj.El ↑J_1) (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i))
                                                           (@plot_fun J_1 (fun (i : NSA.Obj.El ↑J_1) => NSA.Obj.El (cold b).J) (fun (i : NSA.Obj.El ↑J_1) (x_2 : NSA.Obj.El (cold b).J) => Obj.Sub (bay (x (ieval r i)))) (internalSpace Dyn)
                                                              (cold b).B.zoneSpace (fun (i : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn (cold b).J) (fun (i : NSA.Obj.El ↑J_1) (x_2 : NSA.Obj.El (cold b).J) => Sub.instLawZoneSpace) (fun
                                                              (i : NSA.Obj.El ↑J_1) (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i)) fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1))
                                                              (x_2 : NSA.Obj.El ↑J_2 → NSA.Obj.El (cold b).J) (a_2 : Plot x_2) =>
                                                              (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => (reel b).C.Zone (bay (x (ieval r (ieval r_1 i)))).wire) (fun (i : NSA.Obj.El ↑J_2) (x_3 : (reel b).C.Zone (bay (x (ieval r
                                                                 (ieval r_1 i)))).wire) => Obj.Sub (bay (x (ieval r (ieval r_1 i))))) (reel b).C.zoneSpace (reel b).C.zoneSpace (fun (i : NSA.Obj.El ↑J_2) => (reel b).C.zoneLaw (bay (x
                                                                 (ieval r (ieval r_1 i)))).wire) (fun (i : NSA.Obj.El ↑J_2) (x_3 : (reel b).C.Zone (bay (x (ieval r (ieval r_1 i)))).wire) => Sub.instLawZoneSpace) (fun
                                                                 (i : NSA.Obj.El ↑J_2) => hull (bay (x (ieval r (ieval r_1 i))))) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => HX.Obj (reel b).C) (fun (i : NSA.Obj.El ↑J_2) (x : HX.Obj
                                                             (reel b).C) => (reel b).C.Zone x.wire → Obj.Sub x) (Space.prod (internalSpace Dyn) (Space.prod (reel b).C.zoneSpace (reel b).C.zoneSpace)) (Space.hom (reel b).C.zoneSpace
                                                             (reel b).C.zoneSpace) (fun (i : NSA.Obj.El ↑J_2) => instLawProdInternalSpaceDynZoneSpace) (fun (i : NSA.Obj.El ↑J_2) (x : HX.Obj (reel b).C) => instLawForallHom) (fun
                                                             (x : NSA.Obj.El ↑J_2) => hull) (legal_hull J_2) (fun (i : NSA.Obj.El ↑J_2) => bay (x (ieval r (ieval r_1 i)))) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => (Reel.sig
                                                             (reel b)).Wire) (fun (i : NSA.Obj.El ↑J_2) (x : (Reel.sig (reel b)).Wire) => HX.Obj (reel b).C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod
                                                             (reel b).C.zoneSpace (reel b).C.zoneSpace)) (fun (i : NSA.Obj.El ↑J_2) => instLawInternalSpaceDyn) (fun (i : NSA.Obj.El ↑J_2) (x : (Reel.sig (reel b)).Wire) =>
                                                             instLawProdInternalSpaceDynZoneSpace) (fun (x : NSA.Obj.El ↑J_2) => bay) (legal_bay J_2) (fun (i : NSA.Obj.El ↑J_2) => x (ieval r (ieval r_1 i))) (@Plot.app J_2 (fun
                                                             (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J) => W b) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) =>
                                                             instLawElInternalSpaceDyn ↑J) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J) => instLawInternalSpaceDyn) (fun (x_3 : NSA.Obj.El ↑J_2) => x) (@Plot.asLegal J (fun
                                                             (i : NSA.Obj.El ↑J) => W b) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J) => instLawInternalSpaceDyn) x a J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r (ieval r_1 i)) (@Plot.app J_2
                                                             (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun
                                                             (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun
                                                           (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) =>
                                                             instLawElInternalSpaceDyn ↑J) (fun (x : NSA.Obj.El ↑J_2) => ieval r) (legal_ieval_const r J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r_1 i) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (x : NSA.Obj.El ↑J_2) => ieval r_1) (legal_ieval_const r_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => i) (plot_id J_2) :) :) :) :) :) (fun (i : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 i)) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x_3 : NSA.Obj.El ↑J_1) => b.Q.C.Zone (core (x (ieval r x_3)))) (internalSpace Dyn) b.Q.C.zoneSpace (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x_3 : NSA.Obj.El ↑J_1) => b.Q.C.zoneLaw (core (x (ieval r x_3)))) (fun (x : NSA.Obj.El ↑J_2) => x_1) (@Plot.asLegal J_1 (fun (i : NSA.Obj.El ↑J_1) => b.Q.C.Zone (core (x (ieval r i)))) b.Q.C.zoneSpace (fun (i : NSA.Obj.El ↑J_1) => b.Q.C.zoneLaw (core (x (ieval r i)))) x_1 a_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r_1 i) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (x : NSA.Obj.El ↑J_2) => ieval r_1) (legal_ieval_const r_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => i) (plot_id J_2) :) :) :)) :) (fun (i : NSA.Obj.El ↑J_1) => (fun (b : Booth) {a : W b} (U : b.Q.C.Zone (core a)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Obj.Sub (bay a)) (internalSpace Dyn) (cold b).B.zoneSpace (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => hull (bay a) U) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (cold b).J) (a_2 : Plot x) => @legal_auto (Obj.Sub (bay a)) (reel b).C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal (hull (bay a) U) J) b (x_1 i)) (@plot_proof J_1 (fun (i : NSA.Obj.El ↑J_1) => Legal fun (x_2 : NSA.Obj.El (cold b).J) => hull (bay (x (ieval r i))) (x_1 i)) fun (i : NSA.Obj.El ↑J_1) => (fun (b : Booth) {a : W b} (U : b.Q.C.Zone (core a)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Obj.Sub (bay a)) (internalSpace Dyn) (cold b).B.zoneSpace (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (cold b).J) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (cold b).J) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I)
  (x : NSA.Obj.El (cold b).J) => hull
    (bay a) U) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (cold b).J) (a_2 : Plot x) => @legal_auto (Obj.Sub (bay a)) (reel b).C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal (hull (bay a) U) J) b (x_1 i)) :)

theorem frame_white (k : (b.room a).Has U) (j) : (b.white U).frame j = U :=
  Band.zone_hull k

theorem has_pair (k : (b.room a).Has U) (w : (b.room c).Has V) :
    (b.room (Knobs.prod a c)).Has (U.prod V) :=
  ⟨by rw [d_prod]; exact Band.prod_mono k.1 w.1,
   by rw [n_prod]; exact Band.prod_mono k.2 w.2⟩

abbrev pale : Lamp b where
  h := b.cold
  s := b.s.spool
  room := b.room
  prod_n := b.n_prod
  prod_d := b.d_prod
  desc f := b.cold.desc f Classical.ofNonempty
  pad _ := Hom.id _
  mono _ := by intro _ _ _; simp
  natural f := by rw [Hom.comp_id,Hom.id_comp]; rfl
  echo := b.white
  montage {a U} k := by
    have img {X : b.Q.C.Obj} (V : X.Sub) : (Hom.id X).image V = V := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
    rw [img]
    unfold Tune.cell Film.montage
    have hk : (b.white U).still = fun _ => Band.box k := funext fun j =>
      Sub.zone_injective (b.frame_white k j)
    rw [hk]
  product k w := Film.byFrame (fun j => by
    rw [b.frame_white (b.has_pair k w),Film.frame_prod,b.frame_white k,b.frame_white w])

end Booth
