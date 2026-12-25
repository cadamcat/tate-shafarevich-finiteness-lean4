-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Slides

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

variable {t : Tune r.G r.L}

theorem zoomSmall {s : Obs r.L} (t : Tune r.G r.L)
    {I : NSA.Obj} [s.q.Small I] : (t.zoom s).q.Small I :=
  inferInstanceAs (s.q.Small I)

attribute [local instance] zoomSmall

open Slide

variable [Sized h t]

def Playbill.theater (p : Playbill h t) : HX r.L r.sig where
  Pin := h.seat t
  Zone := Slide p
  repr s u := u.repr s
  length u := u.length

  act f := (h.shift f).apply
  act_add := by intros; simp
  act_id := by intros; simp
  act_comp := by intros; simp
  act_add_map := by intros; dsimp only; rw [Hall.shift_add]; simp

  ext := Slide.by_top
  length_mono u v := by
    rw [u.play.incl v.play,u.play.size,v.play.size]
    exact Film.len_mono
  detect s u v := by
    rw [u.play.incl v.play,v.play.incl u.play,u.play.size,v.play.size]
    exact fun k => Film.detect k s

  botZone := Slide.bot p
  imageZone := Slide.image
  cutZone := Slide.ker
  prodZone := Slide.prod

  repr_bot a s := by ext; simp [plays_bot.watch]
  repr_image u f _ y := by
    simp [(plays_image u.play f).watch,Hom.mem_image,u.play.watch]
  repr_cut u f _ x := by
    simp [(plays_ker u.play f).watch,u.play.watch]
  repr_prod u v _ z := by
    simp [(plays_prod u.play v.play).watch,u.play.watch,v.play.watch]
  rank_length u f := by
    rw [(plays_ker u.play f).size,(plays_image u.play f).size,u.play.size]
    exact Film.rank _ _

  pinSpace s := (h.B.pinSpace (t.zoom s)).witness
  zoneSpace := h.filmSpace.witness
  legal_zero s := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Obj.legal_zero J) (Plot.app (Hall.legal_box h J) ‹Plot x›)
  legal_add s := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => Plot.app (Plot.app (Plot.app (Obj.legal_add J_2) (Plot.app (Hall.legal_box h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                      (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›
  legal_act s := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J_3) (Plot.app
                      (Hall.legal_box h J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app
                      (Hall.legal_box h J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Hall.legal_shift h J_3)
                      (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                      (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) ‹Plot x_3›
  legal_length := Slide.legal_length
  legal_botZone := Slide.legal_bot
  legal_imageZone := Slide.legal_image
  legal_cutZone := Slide.legal_ker
  legal_prodZone := Slide.legal_prod
  lift_image {s I A B u f y} hA hB hu hf hy k := by
    obtain ⟨U,hU,e⟩ := Plays.legal.mp hu
    obtain ⟨x,hx,d⟩ := Hom.lift_image (hX := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Hall.legal_box h J) (Plot.app (hA J) ‹Plot x›))
      (hY := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Hall.legal_box h J) (Plot.app (hB J) ‹Plot x›))
      (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Hall.legal_shift h J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))
      (hU := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Film.legal_montage J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hU J) ‹Plot x›)) (hy := by exact fun I => hy I) (fun i => h.shift (f i)) (fun i => (U i).montage)
      y (fun i => by simpa [(plays_image (e i) _).watch] using k i)
    exact ⟨x,hx,fun i => ⟨((e i).watch _).mpr (d i).1,(d i).2⟩⟩

  tuple := h.tuple
  piZone := Slide.pi
  legal_tuple s := by
    suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small s.q (x i)), Plot (α := fun i => Scale.Small s.q (x i))
      (S := trivialSpace Unit) x_1 → Plot (α := fun i => {A : NSA.Obj.El (x i) → (Reel.sig r).Wire} → ((i : NSA.Obj.El (x i)) → HX.Obj.El (Hall.box h (A i)) (Tune.zoom t s)) → HX.Obj.El (Hall.box h (Knobs.pi A)) (Tune.zoom t s))
      (S := Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (Space.hom (Space.hom (internalSpace Dyn) (Space.witness (h.B.pinSpace (Tune.zoom t s)))) (Space.witness (h.B.pinSpace (Tune.zoom t s))))) fun i {A} =>
      Hall.tuple h from fun I => plot_fun (α := fun i => Obj) (β := fun i x => [Scale.Small s.q x] → {A : NSA.Obj.El x → (Reel.sig r).Wire} → ((i : NSA.Obj.El x) → HX.Obj.El (Hall.box h (A i)) (Tune.zoom t s)) → HX.Obj.El (Hall.box h
      (Knobs.pi A)) (Tune.zoom t s)) fun J r_1 x a => plot_fun (α := fun i => Scale.Small s.q (x i)) (β := fun i x_1 => {A : NSA.Obj.El (x i) → (Reel.sig r).Wire} → ((i : NSA.Obj.El (x i)) → HX.Obj.El (Hall.box h (A i))
      (Tune.zoom t s)) → HX.Obj.El (Hall.box h (Knobs.pi A)) (Tune.zoom t s)) fun J_1 r_2 x_1 a => p4h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex (α := fun i => Obj) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => Obj)
      (S := internalSpace Dyn) x› r_2) x_1 ‹Plot (α := fun i => Scale.Small s.q (x (ieval r_2 i))) (S := trivialSpace Unit) x_1›
    refine fun P I hI sm _sm => (?_ : Plot (α := fun i => {A : NSA.Obj.El (I i) → (Reel.sig r).Wire} → ((i : NSA.Obj.El (I i)) → HX.Obj.El (Hall.box h (A i)) (Tune.zoom t s)) → HX.Obj.El (Hall.box h (Knobs.pi A)) (Tune.zoom t s))
                                   (S := Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (Space.hom (Space.hom (internalSpace Dyn) (Space.witness (h.B.pinSpace (Tune.zoom t s)))) (Space.witness (h.B.pinSpace
                                   (Tune.zoom t s))))) fun i {A} => Hall.tuple h)
    have (p : P) := s.small (I p)
    exact plot_fun fun J r_1 x a =>
            @Plot.app J (fun i => NSA.Obj.El (I (ieval r_1 i)) → (Reel.sig r).Wire)
              (fun i x =>
                ((i : NSA.Obj.El (I (ieval r_1 i))) → HX.Obj.El (Hall.box h (x i)) (Tune.zoom t s)) →
                  HX.Obj.El (Hall.box h (Knobs.pi x)) (Tune.zoom t s))
              (Space.hom (internalSpace Dyn) (internalSpace Dyn))
              (Space.hom (Space.hom (internalSpace Dyn) (Space.witness (h.B.pinSpace (Tune.zoom t s))))
                (Space.witness (h.B.pinSpace (Tune.zoom t s))))
              (fun i => instLawForallHom) (fun i x => instLawForallHom)
              (fun i => @Hall.tuple r h (Tune.zoom t s) (I (ieval r_1 i)) inferInstance)
              (@Plot.app J (fun i => Scale.Small (Tune.zoom t s).q (I (ieval r_1 i)))
                (fun i x =>
                  {A : NSA.Obj.El (I (ieval r_1 i)) → (Reel.sig r).Wire} →
                    ((i : NSA.Obj.El (I (ieval r_1 i))) → HX.Obj.El (Hall.box h (A i)) (Tune.zoom t s)) →
                      HX.Obj.El (Hall.box h (Knobs.pi A)) (Tune.zoom t s))
                (trivialSpace Unit)
                (Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn))
                  (Space.hom (Space.hom (internalSpace Dyn) (Space.witness (h.B.pinSpace (Tune.zoom t s))))
                    (Space.witness (h.B.pinSpace (Tune.zoom t s)))))
                (fun i => instLawTrivialSpaceUnit (Scale.Small (Tune.zoom t s).q (I (ieval r_1 i))))
                (fun i x => instLawForallHom)
                (fun i [Scale.Small (Tune.zoom t s).q (I (ieval r_1 i))] =>
                  @Hall.tuple r h (Tune.zoom t s) (I (ieval r_1 i)) inferInstance)
                (@Plot.app J (fun i => Scale.Small r.L (I (ieval r_1 i)))
                  (fun i x =>
                    [Scale.Small (Tune.zoom t s).q (I (ieval r_1 i))] →
                      {A : NSA.Obj.El (I (ieval r_1 i)) → (Reel.sig r).Wire} →
                        ((i : NSA.Obj.El (I (ieval r_1 i))) → HX.Obj.El (Hall.box h (A i)) (Tune.zoom t s)) →
                          HX.Obj.El (Hall.box h (Knobs.pi A)) (Tune.zoom t s))
                  (trivialSpace Unit)
                  (Space.hom (trivialSpace Unit)
                    (Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn))
                      (Space.hom
                        (Space.hom (internalSpace Dyn) (Space.witness (h.B.pinSpace (Tune.zoom t s))))
                        (Space.witness (h.B.pinSpace (Tune.zoom t s))))))
                  (fun i => instLawTrivialSpaceUnit (Scale.Small r.L (I (ieval r_1 i))))
                  (fun i x => instLawForallHom)
                  (fun i [Scale.Small r.L (I (ieval r_1 i))]
                      [Scale.Small (Tune.zoom t s).q (I (ieval r_1 i))] =>
                    @Hall.tuple r h (Tune.zoom t s) (I (ieval r_1 i)) inferInstance)
                  (@Plot.app J (fun i => Obj)
                    (fun i x =>
                      [Scale.Small r.L x] →
                        [Scale.Small (Tune.zoom t s).q x] →
                          {A : NSA.Obj.El x → (Reel.sig r).Wire} →
                            ((i : NSA.Obj.El x) → HX.Obj.El (Hall.box h (A i)) (Tune.zoom t s)) →
                              HX.Obj.El (Hall.box h (Knobs.pi A)) (Tune.zoom t s))
                    (internalSpace Dyn)
                    (Space.hom (trivialSpace Unit)
                      (Space.hom (trivialSpace Unit)
                        (Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn))
                          (Space.hom
                            (Space.hom (internalSpace Dyn) (Space.witness (h.B.pinSpace (Tune.zoom t s))))
                            (Space.witness (h.B.pinSpace (Tune.zoom t s)))))))
                    (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type))
                    (fun i x => instLawForallHom)
                    (fun x I [Scale.Small r.L I] [Scale.Small (Tune.zoom t s).q I] =>
                      @Hall.tuple r h (Tune.zoom t s) I inferInstance)
                    (Hall.legal_tuple h J) (fun i => I (ieval r_1 i))
                    (@Plot.app J (fun i => NSA.Obj.El ↑P) (fun i x => Obj) (internalSpace Dyn)
                      (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑P)
                      (fun i x => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun x => I)
                      (Plot.asLegal hI J) (fun i => ieval r_1 i)
                      (@Plot.app J (fun i => NSA.Obj.El ↑J) (fun i x => NSA.Obj.El ↑P) (internalSpace Dyn)
                        (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J)
                        (fun i x => instLawElInternalSpaceDyn ↑P) (fun x => ieval r_1)
                        (legal_ieval_const r_1 J) (fun i => i) (plot_id J))))
                  (fun i => this (ieval r_1 i)) (plot_proof fun i => this (ieval r_1 i)))
                (fun i => sm (ieval r_1 i)) (plot_proof fun i => sm (ieval r_1 i)))
              (fun i => x i) ‹Plot x›
  legal_piZone := Slide.legal_pi
  tuple_eval {s I} _ _ hA _ hx i := by
    have := s.small I
    exact h.tuple_get hA hx i
  tuple_ext {s I} _ _ hA := by
    have := s.small I
    exact h.joint hA
  repr_pi hA u hu x := by
    obtain ⟨U,hU,e⟩ := Plays.legal.mp hu
    rw [(plays_pi hA hU e).watch,h.mem_pi hA hU]
    exact forall_congr' fun i => ((e i).watch _).symm

  rplot u := ∃ U, p.Stock U ∧ ∀ i, Plays (U i) (u i)
