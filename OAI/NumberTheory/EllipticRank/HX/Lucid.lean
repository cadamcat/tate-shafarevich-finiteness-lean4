-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Image

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

namespace Obj

/-- Bottom denominator. -/
class Lucid (X : C.Obj) : Prop where den (X) : X.den = ⊥
/-- Greatest numerator, bottom denominator (we don't globally assume a greatest zone). -/
class Whole (X : C.Obj) : Prop extends Lucid X where le (X) (U : C.Zone X.wire) : U ≤ X.num

instance [X.Lucid] [Y.Lucid] : Lucid (no_index (X ×ₕ Y)) := ⟨by
  change X.den.prod Y.den = ⊥
  ext; simp [Lucid.den X,Lucid.den Y,Pin.ext_iff]⟩

instance [X.Whole] [Y.Whole] : Whole (no_index (X ×ₕ Y)) where
  le U := by
    change U ≤ X.num.prod Y.num
    intro t z hz
    exact Zone.mem_prod.mpr ⟨Whole.le X _ (Zone.act_mem_image (Knobs.fst ..) hz),
      Whole.le Y _ (Zone.act_mem_image (Knobs.snd ..) hz)⟩

section
variable [X.Lucid] [Y.Lucid] [Z.Lucid]

theorem Lucid.dim (X : C.Obj) [X.Lucid] : X.dim = X.num.dim := by
  simp [Obj.dim,Sub.dim,Lucid.den]

theorem Sub.dim_zone (U : X.Sub) : U.dim = U.zone.dim := by
  simp [Sub.dim,Lucid.den]

namespace El

/-- Underlying pin. -/
def raw (x : X.El s) : C.Pin s X.wire :=
  Obj.lift (fun p _ => p) (by simp [Lucid.den,sub_eq_zero]) x

@[simp] theorem raw_view (p : C.Pin s X.wire) (h) : (X.view p h).raw = p := rfl

@[simp] theorem raw_num (x : X.El s) : x.raw ∈ₕ X.num := by
  induction x using El.ind; assumption

@[simp] theorem view_raw (x : X.El s) : X.view _ x.raw_num = x := by
  induction x using El.ind; rfl

theorem legal_raw : Legal (@raw G kx C s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Lucid (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → El (x i) s), Plot x_2 → Plot fun i => raw (x_2 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X hX l hl x hx => (?_ : Plot fun i => raw (x i))
  obtain ⟨p,hp,h,rfl⟩ := plot_el hx
  exact hp

@[simp] theorem raw_inj {x y : X.El s} : x.raw = y.raw ↔ x = y := by
  induction x using El.ind; induction y using El.ind; simp [Lucid.den,sub_eq_zero]

@[simp] theorem raw_zero : (0 : X.El s).raw = 0 := rfl

@[simp] theorem raw_add (x y : X.El s) : (x+y).raw = x.raw + y.raw := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem raw_neg (x : X.El s) : (-x).raw = -x.raw := by
  induction x using El.ind; rfl

@[simp] theorem raw_sub (x y : X.El s) : (x-y).raw = x.raw - y.raw := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem raw_fst (z : (X ×ₕ Y).El s) : z.fst.raw = z.raw.fst := by
  induction z using El.ind; rfl
@[simp] theorem raw_snd (z : (X ×ₕ Y).El s) : z.snd.raw = z.raw.snd := by
  induction z using El.ind; rfl
@[simp] theorem raw_pair (x : X.El s) (y : Y.El s) : (x.pair y).raw = x.raw.pair y.raw := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem raw_hom {f} (h : Descends X Y f) (x : X.El s) :
    (h.hom x).raw = C.act f x.raw := by
  induction x using El.ind; simp

@[simp] theorem raw_sub_mem (x : X.El s) (U : X.Sub) : x.raw ∈ₕ U.zone ↔ x ∈ₕ U := by
  induction x using El.ind; simp

end El

end

variable (X Y) [X.Whole] [Y.Whole]

/-- Any zone gives a subobject. -/
def subzone (U : C.Zone X.wire) : X.Sub :=
  ⟨U,by rw [Lucid.den]; exact bot_le,Whole.le X U⟩

theorem legal_subzone : Legal (@subzone G kx C) := by unfold subzone; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                        (↑J_1 ⟶ᵢ ↑J)) (x_1 : ∀ (j : NSA.Obj.El ↑J_1), Whole (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1))
                                                        (x_2 : (j : NSA.Obj.El ↑J_2) → C.Zone (x (ieval r (ieval r_1 j))).wire) (a : Plot x_2) => @Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => x_2 i ≤ (x (ieval r (ieval r_1 i))).num) (fun
                                                        (i : NSA.Obj.El ↑J_2) (x_3 : x_2 i ≤ (x (ieval r (ieval r_1 i))).num) => Obj.Sub (x (ieval r (ieval r_1 i)))) (trivialSpace Unit) C.zoneSpace (fun (i : NSA.Obj.El ↑J_2) =>
                                                        instLawTrivialSpaceUnit (x_2 i ≤ (x (ieval r (ieval r_1 i))).num)) (fun (i : NSA.Obj.El ↑J_2) (x_3 : x_2 i ≤ (x (ieval r (ieval r_1 i))).num) => Sub.instLawZoneSpace) (fun
                                                        (i : NSA.Obj.El ↑J_2) => Sub.mk (x_2 i) ((fun {G : Scale} {kx : Sig G} {C : HX G kx} (X : HX.Obj C) [Whole X] (U : C.Zone X.wire) => Eq.mpr (id (congrArg (fun (_a : C.Zone X.wire) =>
                                                        _a ≤ U) (Lucid.den X))) bot_le) (x (ieval r (ieval r_1 i))) (x_2 i))) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => (x (ieval r (ieval r_1 i))).den ≤ x_2 i) (fun (i : NSA.Obj.El ↑J_2)
                                                        (x_3 : (x (ieval r (ieval r_1 i))).den ≤ x_2 i) => x_2 i ≤ (x (ieval r (ieval r_1 i))).num → Obj.Sub (x (ieval r (ieval r_1 i)))) (trivialSpace Unit) (Space.hom
                                                        (trivialSpace Unit) C.zoneSpace) (fun (i : NSA.Obj.El ↑J_2) => instLawTrivialSpaceUnit ((x (ieval r (ieval r_1 i))).den ≤ x_2 i)) (fun (i : NSA.Obj.El ↑J_2) (x_3 : (x (ieval r
                                                        (ieval r_1 i))).den ≤ x_2 i) => instLawForallHom) (fun (i : NSA.Obj.El ↑J_2) => Sub.mk (x_2 i)) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => C.Zone (x (ieval r (ieval r_1 i))).wire)
                                                        (fun (i : NSA.Obj.El ↑J_2) (x_3 : C.Zone (x (ieval r (ieval r_1 i))).wire) => (x (ieval r (ieval r_1 i))).den ≤ x_3 → x_3 ≤ (x (ieval r (ieval r_1 i))).num → Obj.Sub (x (ieval r
                                                        (ieval r_1 i)))) C.zoneSpace (Space.hom (trivialSpace Unit) (Space.hom (trivialSpace Unit) C.zoneSpace)) (fun (i : NSA.Obj.El ↑J_2) => C.zoneLaw (x (ieval r (ieval r_1 i))).wire) (fun
                                                        (i : NSA.Obj.El ↑J_2) (x_3 : C.Zone (x (ieval r (ieval r_1 i))).wire) => instLawForallHom) (fun (i : NSA.Obj.El ↑J_2) => Sub.mk) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => HX.Obj C)
                                                        (fun (i : NSA.Obj.El ↑J_2) (x : HX.Obj C) => (zone : C.Zone x.wire) → x.den ≤ zone → zone ≤ x.num → Obj.Sub x) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))
                                                        (Space.hom C.zoneSpace (Space.hom (trivialSpace Unit) (Space.hom (trivialSpace Unit) C.zoneSpace))) (fun (i : NSA.Obj.El ↑J_2) => instLawProdInternalSpaceDynZoneSpace) (fun
                                                        (i : NSA.Obj.El ↑J_2) (x : HX.Obj C) => instLawForallHom) (fun (x : NSA.Obj.El ↑J_2) => @Sub.mk G kx C) (Sub.legal_mk J_2) (fun (i : NSA.Obj.El ↑J_2) => x (ieval r (ieval r_1 i)))
                                                        (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J) => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn)
                                                        (Space.prod C.zoneSpace C.zoneSpace)) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J) =>
                                                        instLawProdInternalSpaceDynZoneSpace) (fun (x_3 : NSA.Obj.El ↑J_2) => x) (Plot.asLegal ‹Plot x› J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r (ieval r_1 i)) (@Plot.app J_2 (fun
                                                        (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) =>
                                                        instLawElInternalSpaceDyn ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J) (fun (x : NSA.Obj.El ↑J_2) => ieval r) (legal_ieval_const r J_2) (fun
                                                        (i : NSA.Obj.El ↑J_2) => ieval r_1 i) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (internalSpace Dyn)
                                                        (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (x : NSA.Obj.El ↑J_2) =>
                                                        ieval r_1) (legal_ieval_const r_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => i) (plot_id J_2))))) (fun (i : NSA.Obj.El ↑J_2) => x_2 i) ‹Plot x_2›) (fun (i : NSA.Obj.El ↑J_2) =>
                                                        (fun {G : Scale} {kx : Sig G} {C : HX G kx} (X : HX.Obj C) [Whole X] (U : C.Zone X.wire) => Eq.mpr (id (congrArg (fun (_a : C.Zone X.wire) => _a ≤ U) (Lucid.den X))) bot_le) (x
                                                        (ieval r (ieval r_1 i))) (x_2 i)) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} (X : HX.Obj C) [Whole X] (U : C.Zone X.wire) => Eq.mpr (id
                                                        (congrArg (fun (_a : C.Zone X.wire) => _a ≤ U) (Lucid.den X))) bot_le) (x (ieval r (ieval r_1 i))) (x_2 i))) (fun (i : NSA.Obj.El ↑J_2) => Whole.le (x (ieval r (ieval r_1 i))) (x_2 i))
                                                        (plot_proof fun (i : NSA.Obj.El ↑J_2) => Whole.le (x (ieval r (ieval r_1 i))) (x_2 i))

@[simp] theorem zone_subzone (U) : (X.subzone U).zone = U := rfl

@[simp] theorem dim_subzone (U) : (X.subzone U).dim = U.dim := Sub.dim_zone _

@[simp] theorem mem_subzone (U) (x : X.El s) : x ∈ₕ X.subzone U ↔ x.raw ∈ₕ U :=
  (El.raw_sub_mem x _).symm

theorem descends (f) : Descends X Y f :=
  ⟨Whole.le Y _, by rw [Lucid.den X,Zone.image_bot]; exact bot_le⟩

/-- Any wire map descends. -/
def byMap (f : kx.Arr X.wire Y.wire) : X ⟶ₕ Y := (X.descends Y f).hom

theorem legal_byMap : Legal (@byMap G kx C) := by unfold byMap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                                    (Plot.app (Plot.app (Descends.legal_hom J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) ‹Plot x_4›) (plot_proof fun i => descends (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1
  (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_4 i))

@[simp] theorem raw_byMap (f) (x : X.El s) :
    (X.byMap Y f x).raw = C.act f x.raw := El.raw_hom _ _

@[simp] theorem zone_byMap_image (f) (U : X.Sub) :
    ((X.byMap Y f).image U).zone = U.zone.image f := by
  simp [byMap,Descends.zone_image,Lucid.den]

theorem byMap_comp (Z : C.Obj) [Z.Whole] (f) (g) :
    X.byMap Z (Knobs.Arr.comp g f) = (Y.byMap Z g).comp (X.byMap Y f) := by
  apply Hom.ext; intro; rw [← El.raw_inj]; simp

@[simp] theorem byMap_id : X.byMap X (Knobs.id _) = Hom.id X := rfl

@[simp] theorem byMap_zero : X.byMap Y 0 = 0 := rfl

@[simp] theorem byMap_add (f g) :
    X.byMap Y (f+g) = X.byMap Y f + X.byMap Y g := by
  apply Hom.ext; intro
  apply El.raw_inj.mp; rw [Hom.add_apply]; simp

end Obj
end OAI.NumberTheory.RankCircuits.HX
