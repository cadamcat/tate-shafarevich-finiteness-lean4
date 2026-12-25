-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.DescPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {X Y Z : C.Obj} {A B : I → C.Obj} {f : X ⟶ₕ Y}

/-- A wire spelling of a given morphism. -/
abbrev Spell (f : X ⟶ₕ Y) :=
  {u : kx.Arr X.wire Y.wire // ∃ h : Descends X Y u, h.hom = f}

namespace Spell

theorem desc (p : Spell f) : Descends X Y p.val := p.prop.choose
theorem hom (p : Spell f) : p.desc.hom = f := p.prop.choose_spec

def ofDesc {u} (h : Descends X Y u) : Spell h.hom :=
  ⟨u,h,rfl⟩

def id (X : C.Obj) : Spell (Hom.id X) := ofDesc (Descends.id X)
def zero (X Y : C.Obj) : Spell (0 : X ⟶ₕ Y) := ofDesc (Descends.zero X Y)
def fst (X Y : C.Obj) : Spell (Hom.fst X Y) := ofDesc (Descends.fst X Y)
def snd (X Y : C.Obj) : Spell (Hom.snd X Y) := ofDesc (Descends.snd X Y)

def move {g : X ⟶ₕ Y} (p : Spell f) (h : f = g) : Spell g :=
  ⟨p.val,p.desc,p.hom.trans h⟩

def comp {g : Y ⟶ₕ Z} (q : Spell g) (p : Spell f) : Spell (g.comp f) :=
  ⟨_,q.desc.comp p.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

def pair {g : X ⟶ₕ Z} (p : Spell f) (q : Spell g) : Spell (f.pair g) :=
  ⟨_,p.desc.pair q.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    · induction x using Obj.El.ind; simp
    · induction x using Obj.El.ind; simp⟩

def add {g : X ⟶ₕ Y} (p : Spell f) (q : Spell g) : Spell (f+g) :=
  ⟨_,p.desc.add q.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

def neg (p : Spell f) : Spell (-f) :=
  ⟨_,p.desc.neg,by
    conv_rhs => rw [←p.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

variable [G.Small I]

def pi {v : ∀ i, X ⟶ₕ A i} (p : ∀ i, Spell (v i))
    (hA : Legal A) (hp : Legal p) : Spell (Hom.pi v) :=
  ⟨_,Descends.tuple (hA := by exact fun I => hA I) (hf := by exact fun I_1 => plot_fun fun J r x a => plot_val (Plot.app (hp J) a)) (fun i => (p i).desc),by
    rw [Descends.hom_tuple (hA := by exact fun I => hA I) (hf := by exact fun I_1 => plot_fun fun J r x a => plot_val (Plot.app (hp J) a)) (fun i => (p i).desc)]
    simp only [hom]⟩

def block {v : ∀ i, A i ⟶ₕ B i} (p : ∀ i, Spell (v i))
    (hA : Legal A) (hB : Legal B)
    (hp : Legal p) : Spell (Hom.block v) :=
  ⟨_,Descends.block (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hf := by exact fun I_1 => plot_fun fun J r x a => plot_val (Plot.app (hp J) a)) (fun i => (p i).desc),by
    rw [Descends.hom_block (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hf := by exact fun I_1 => plot_fun fun J r x a => plot_val (Plot.app (hp J) a)) (fun i => (p i).desc)]
    simp only [hom]⟩

def eval (A : I → C.Obj) (i : I) : Spell (Hom.eval A i) := ofDesc (Descends.eval A i)

def single (A : I → C.Obj) (i : I) (hA : Legal A) :
    Spell (Hom.single A i) :=
  (ofDesc (Descends.single (hA := by exact fun I => hA I) A i)).move (Descends.hom_single hA)

def codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) : Spell (Hom.codiag I X) :=
  ofDesc (Descends.codiag I X)

theorem legal_ofDesc : Legal (@ofDesc G kx C) := by unfold ofDesc; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a_1 => @plot_subtype_mk J_3 (fun i => kx.Arr (x
                                                      (ieval r (ieval r_1 (ieval r_2 i)))).wire (x_1 (ieval r_1 (ieval r_2 i))).wire) (internalSpace Dyn) (fun i => kx.arrLaw (x (ieval r (ieval r_1 (ieval r_2 i)))).wire (x_1 (ieval r_1
                                                      (ieval r_2 i))).wire) (fun i u => ∃ (h : Descends (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) u), Descends.hom h = Descends.hom (x_3 i)) (fun i => x_2
                                                      (ieval r_2 i)) (fun i => ofDesc._proof_1 (x_3 i)) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :)

theorem legal_id : Legal (@id G kx C) := by unfold id; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_ofDesc J) a) a) (Plot.app (Knobs.Coherent.legal_id J) (Plot.app (Obj.legal_wire J) a))) (plot_proof
  fun i => Descends.id (x i))

theorem legal_zero : Legal (@zero G kx C) := by unfold zero; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_ofDesc J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                  (legal_ieval_const r J_1) (plot_id J_1)))) a_1) (Plot.app (Plot.app (Knobs.Coherent.legal_zero J_1) (Plot.app (Obj.legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                  (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Obj.legal_wire J_1) a_1))) (plot_proof fun i => Descends.zero (x (ieval r i)) (x_1 i))

theorem legal_fst : Legal (@fst G kx C) := by unfold fst; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_ofDesc J_1) (Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app
                                                (Knobs.Coherent.legal_fst J_1) (Plot.app (Obj.legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Obj.legal_wire J_1) a_1)))
                                                (plot_proof fun i => Descends.fst (x (ieval r i)) (x_1 i))

theorem legal_snd : Legal (@snd G kx C) := by unfold snd; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_ofDesc J_1) (Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) a_1) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_1) (Plot.app (Obj.legal_wire J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Obj.legal_wire J_1) a_1))) (plot_proof fun i => Descends.snd (x (ieval r i)) (x_1 i))

theorem legal_move : Legal (@move G kx C) := by unfold move; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                  fun J_5 r_4 x_5 a_1 => @plot_subtype_mk J_5 (fun i => kx.Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))).wire (x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                                  (ieval r_4 i))))).wire) (internalSpace Dyn) (fun i => kx.arrLaw (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))).wire (x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                                  (ieval r_4 i))))).wire) (fun i u => ∃ (h : Descends (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                                  (ieval r_4 i))))) u), Descends.hom h = x_3 (ieval r_3 (ieval r_4 i))) (fun i => ↑(x_4 (ieval r_4 i))) (fun i => move._proof_1 (x_4 (ieval r_4 i)) (x_5 i)) (plot_val (Plot.app
  (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :))

theorem legal_comp : Legal (@comp G kx C) := by unfold comp; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                  fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => @plot_subtype_mk J_6 (fun i => kx.Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))).wire (x_2 (ieval r_2
                                                  (ieval r_3 (ieval r_4 (ieval r_5 i))))).wire) (internalSpace Dyn) (fun i => kx.arrLaw (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))).wire (x_2 (ieval r_2
                                                  (ieval r_3 (ieval r_4 (ieval r_5 i))))).wire) (fun i u => ∃ (h : Descends (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4
                                                  (ieval r_5 i))))) u), Descends.hom h = Hom.comp (x_4 (ieval r_4 (ieval r_5 i))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (fun i => Knobs.Arr.comp (x_5 (ieval r_5 i)).val (x_6 i).val)
                                                  (fun i => (comp (x_5 (ieval r_5 i)) (x_6 i)).property) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_6) (Plot.app (Obj.legal_wire J_6) (Plot.app
  (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))))))))) (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (plot_val (Plot.app (Plot.asLegal a_5 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) (plot_val a_6))

theorem legal_pair : Legal (@pair G kx C) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                  fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => @plot_subtype_mk J_6 (fun i => kx.Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))).wire (Obj.prod (x_1
                                                  (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))).wire) (internalSpace Dyn) (fun i => kx.arrLaw (x (ieval r (ieval r_1
                                                  (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4
                                                  (ieval r_5 i)))))).wire) (fun i u => ∃ (h : Descends (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4
                                                  (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) u), Descends.hom h = Hom.pair (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))))
                                                  (fun i => Knobs.Arr.pair ↑(x_5 (ieval r_5 i)) ↑(x_6 i)) (fun i => pair._proof_2 (x_5 (ieval r_5 i)) (x_6 i)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_6)
  (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :) (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.asLegal a_2 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6)
  (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :) :) :) :) :) :) :) :) (plot_val (Plot.app (Plot.asLegal a_5 J_6)
  (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6) :) :)) :) (plot_val a_6) :)

theorem legal_add : Legal (@add G kx C) := by unfold add; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                fun J_5 r_4 x_5 a_5 => @plot_subtype_mk J_5 (fun i => kx.Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))).wire (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))).wire)
                                                (internalSpace Dyn) (fun i => kx.arrLaw (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))).wire (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))).wire) (fun i u =>
                                                ∃ (h : Descends (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) u), Descends.hom h = x_2 (ieval r_2 (ieval r_3
                                                (ieval r_4 i))) + x_3 (ieval r_3 (ieval r_4 i))) (fun i => ↑(x_4 (ieval r_4 i)) + ↑(x_5 i)) (fun i => add._proof_2 (x_4 (ieval r_4 i)) (x_5 i)) (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_hadd J_5) (Plot.app (Obj.legal_wire J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :) :) :) :) :) (Plot.app (Obj.legal_wire J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :) :) :) :) (plot_val (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5) :) :)) :) (plot_val a_5) :)

set_option maxHeartbeats 20000000 in
theorem legal_neg : Legal (@neg G kx C) := by unfold neg; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => @plot_subtype_mk J_3 (fun i => kx.Arr (x (ieval r
                                                (ieval r_1 (ieval r_2 i)))).wire (x_1 (ieval r_1 (ieval r_2 i))).wire) (internalSpace Dyn) (fun i => kx.arrLaw (x (ieval r (ieval r_1 (ieval r_2 i)))).wire (x_1 (ieval r_1
                                                (ieval r_2 i))).wire) (fun i u => ∃ (h : Descends (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))) u), Descends.hom h = -x_2 (ieval r_2 i)) (fun i => -↑(x_3 i))
                                                (fun i => neg._proof_2 (x_3 i)) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_neg J_3) (Plot.app (Obj.legal_wire J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Obj.legal_wire J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (plot_val a_3) :)

set_option maxRecDepth 100000 in
theorem legal_pi : Legal (@pi G kx C) := by unfold pi; (set_option backward.isDefEq.respectTransparency false in
                                                                 let q10 := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)
                                                                 let q15 := internalSpace Dyn
                                                                 let q16 := Space.hom q15 q10
                                                                 let q21 := trivialSpace Unit
                                                                 let q30 := kx.toKnobs
                                                                 let q195 := Space.hom q21 (Space.hom q21 q15)
                                                                 let q225 := Space.hom (Space.hom q15 q15) q195
                                                                 let q257 := Space.hom (Space.hom q15 C.zoneSpace) q225
                                                                 let q290 := Space.hom q21 q257
                                                                 have q322 := fun {q291 : Obj} {q292 : HX.Obj C} {q293 : NSA.Obj.El q291 → HX.Obj C} [q294 : Scale.Small G q291] {q295 : (i : NSA.Obj.El q291) → Hom q292 (q293 i)} (q296 : (i : NSA.Obj.El q291) → Spell
                                                                   (q295 i)) (q297 : Legal q293) (q298 : Legal q296) => have q301 := (fun (q299 : NSA.Obj.El q291) => @desc G kx C q292 (q293 q299) (q295 q299) (q296 q299) :);
                                                                   have q310 := (fun (q303 : Probe) => have q308 := (fun (q304 : Probe) (q305 : NSA.Obj.El (Arr q304.obj q303.obj)) (q306 : NSA.Obj.El q304.obj → NSA.Obj.El q291)
                                                                   (q307 : Plot q306) => plot_val (Plot.app (q298 q304) q307) :); (@plot_fun q303 (fun i => NSA.Obj.El q291) (fun i x => q30.Arr q292.wire (q293 x).wire) q15 q15 (fun i =>
                                                                   instLawElInternalSpaceDyn q291) (fun i x => q30.arrLaw q292.wire (q293 x).wire) (fun i i_1 => (q296 i_1).val) q308 :) :);
                                                                   have q311 := (@Descends.tuple _ _ _ _ q294 _ _ _ q301 (fun (q302 : Probe) => q297 q302) q310 :); have q312 := (@Descends.hom_tuple _ _ _ _ q294 _ _ _ q301 (fun
                                                                   (q302 : Probe) => q297 q302) q310 :); have q313 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi q295) q312 :); have q316 := (fun (q314 : NSA.Obj.El q291) => @hom G kx C q292
                                                                   (q293 q314) (q295 q314) (q296 q314) :); have q317 := (@congrArg _ (Hom q292 (Obj.pi fun i => q293 i)) _ _ Hom.pi (funext q316) :); have q318 := (@congrArg _ (Hom q292
                                                                   (Obj.pi fun i => q293 i) → Prop) _ _ Eq q317 :); have q319 := (@eq_self (Hom q292 (Obj.pi fun i => q293 i)) (Hom.pi fun i => q295 i) :); have q320 := (of_eq_true (Eq.trans
                                                                   (congrFun' q318 (Hom.pi q295)) q319) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.pi q295) q311 (Eq.mpr (_root_.id q313) q320) :)
                                                                 let q325 := Space.hom q16 q290
                                                                 exact fun (q1 : Probe) => have q327 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                   have q324 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → HX.Obj C) (q9 : Plot q8) => have q289 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                   (Arr q11.obj q6.obj)) (q13 : (j : NSA.Obj.El q11.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q12 j))) → HX.Obj C) (q14 : Plot q13) => have q256 := (fun (q17 : Probe)
                                                                   (q18 : NSA.Obj.El (Arr q17.obj q11.obj)) (q19 : ∀ (j : NSA.Obj.El q17.obj), Scale.Small G (q4 (ieval q7 (ieval q12 (ieval q18 j))))) (q20 : Plot q19) => have q224 := (fun
                                                                   (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q17.obj)) (q24 : (j : NSA.Obj.El q22.obj) → (i : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 j)))))) → Hom (q8
                                                                   (ieval q12 (ieval q18 (ieval q23 j)))) (q13 (ieval q18 (ieval q23 j)) i)) (q25 : Plot q24) => have q194 := (fun (q26 : Probe) (q27 : NSA.Obj.El (Arr q26.obj q22.obj))
                                                                   (q28 : (j : NSA.Obj.El q26.obj) → (i : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 j))))))) → Spell (q24 (ieval q27 j) i)) (q29 : Plot q28) =>
                                                                   have q166 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q26.obj)) (q33 : ∀ (j : NSA.Obj.El q31.obj), Legal (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 j))))))
                                                                   (q34 : Plot q33) => have q137 := (fun (q110 : Probe) (q111 : NSA.Obj.El (Arr q110.obj q31.obj)) (q112 : ∀ (j : NSA.Obj.El q110.obj), Legal (q28 (ieval q32 (ieval q111 j))))
                                                                   (q113 : NSA.Obj.El q110.obj) => have q114 := (q19 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113)))) :); have q117 := (fun (q115 : NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                   (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))))) => @desc G kx C (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))) (q13
                                                                   (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))) q115) (q24 (ieval q27 (ieval q32 (ieval q111 q113))) q115) (q28 (ieval q32 (ieval q111 q113)) q115) :);
                                                                   have q126 := (fun (q119 : Probe) => have q124 := (fun (q120 : Probe) (q121 : NSA.Obj.El (Arr q120.obj q119.obj)) (q122 : NSA.Obj.El q120.obj → NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))))) (q123 : Plot q122) => plot_val (Plot.app (q112 q113 q120) q123) :); (@plot_fun q119
                                                                   (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))))) (fun i x => q30.Arr (q8 (ieval q12 (ieval q18 (ieval q23
                                                                   (ieval q27 (ieval q32 (ieval q111 q113))))))).wire (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))) x).wire) q15 q15 (fun i =>
                                                                   instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))))) (fun i x => q30.arrLaw (q8 (ieval q12 (ieval q18
                                                                   (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))).wire (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))) x).wire) (fun i i_1 => (q28 (ieval q32
                                                                   (ieval q111 q113)) i_1).val) q124 :) :); have q127 := (@Descends.tuple _ _ _ _ q114 _ _ _ q117 (fun (q118 : Probe) => q33 (ieval q111 q113) q118) q126 :);
                                                                   have q128 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi (q24 (ieval q27 (ieval q32 (ieval q111 q113))))) (@Descends.hom_tuple G kx C _ q114 _ _ _ q117 (fun
                                                                   (q118 : Probe) => q33 (ieval q111 q113) q118) q126) :); have q131 := (fun (q129 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                   (ieval q111 q113))))))))) => @hom G kx C (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))) (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                   (ieval q111 q113))))) q129) (q24 (ieval q27 (ieval q32 (ieval q111 q113))) q129) (q28 (ieval q32 (ieval q111 q113)) q129) :); have q132 := (@congrArg _ (Hom (q8 (ieval q12
                                                                   (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))) (Obj.pi fun i => q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))) i)) _ _ Hom.pi
                                                                   (funext q131) :); have q133 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))))) (Obj.pi fun i => q13 (ieval q18
                                                                   (ieval q23 (ieval q27 (ieval q32 (ieval q111 q113))))) i) → Prop) _ _ Eq q132 :); have q134 := (congrFun' q133 (Hom.pi (q24 (ieval q27 (ieval q32 (ieval q111 q113))))) :);
                                                                   have q135 := (Eq.mpr (_root_.id q128) (of_eq_true (Eq.trans q134 (@eq_self _ _))) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32
                                                                   (ieval q111 q113))))) q127 q135 :) :); have q138 : (∀ (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q31.obj)) (q37 : ∀ (j : NSA.Obj.El q35.obj), Legal (α := (i : NSA.Obj.El
                                                                                                            (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 j))))))))) → Spell (q24 (ieval q27 (ieval q32
                                                                                                            (ieval q36 j))) i)) (q28 (ieval q32 (ieval q36 j)))), Plot (α := fun (i : NSA.Obj.El q35.obj) => Legal (α := (i_1 : NSA.Obj.El (q4
                                                                                                            (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))))) → Spell (q24 (ieval q27 (ieval q32
                                                                                                            (ieval q36 i))) i_1)) (q28 (ieval q32 (ieval q36 i)))) (S := q21) q37 → Plot (α := fun (i : NSA.Obj.El q35.obj) =>
                                                                                                            { u : q30.Arr (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))).wire (Obj.wire (C := C) (Obj.pi
                                                                                                                (I := q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i)))))))) fun (i_1 : NSA.Obj.El (q4
                                                                                                                (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))))) => q13 (ieval q18 (ieval q23 (ieval q27
                                                                                                                (ieval q32 (ieval q36 i))))) i_1)) // ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                                                                (ieval q36 i))))))) (Obj.pi (I := q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i)))))))) fun
                                                                                                                (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))))) => q13 (ieval q18
                                                                                                                (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))) i_1) u), Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32
                                                                                                            (ieval q36 i)))) }) (S := q15) fun (i : NSA.Obj.El q35.obj) => ⟨Knobs.tuple fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                                                            (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))))) => (q28 (ieval q32 (ieval q36 i)) i_1).val (p := fun (u : q30.Arr
                                                                                                            (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))).wire (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                                                            (ieval q36 i))))) i_1).wire) => ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))) (q13
                                                                                                            (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))) i_1) u), Descends.hom h = q24 (ieval q27 (ieval q32
                                                                                                            (ieval q36 i))) i_1), (fun (i : NSA.Obj.El q35.obj) => q137 q35 q36 q37 i) i⟩) := (fun (q35 : Probe) (q36 : NSA.Obj.El
                                                                   (Arr q35.obj q31.obj)) (q37 : ∀ (j : NSA.Obj.El q35.obj), Legal (q28 (ieval q32 (ieval q36 j)))) (q38 : Plot q37) =>
                                                                   have q70 : (∀ (q39 : NSA.Obj.El q35.obj), ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 q39))))))) (Obj.pi fun i => q13 (ieval q18
                                                                     (ieval q23 (ieval q27 (ieval q32 (ieval q36 q39))))) i) (Knobs.tuple fun i => (q28 (ieval q32 (ieval q36 q39)) i).val)), Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32
                                                                     (ieval q36 q39))))) := (fun (q39 : NSA.Obj.El q35.obj) => let q40 := (ieval q32 (ieval q36 q39) :); let q41 := (ieval q27 q40 :); let q43 := (ieval q18 (ieval q23 q41) :);
                                                                   let q44 := (ieval q12 q43 :); let q45 := (q4 (ieval q7 q44) :); let q46 := (q8 q44 :); have q48 := (fun (q42 : NSA.Obj.El q45) => @desc G kx C q46 (q13 q43 q42)
                                                                   (q24 q41 q42) (q28 q40 q42) :); let q56 := (q46.wire :); have q58 := (fun (q50 : Probe) => have q55 := (fun (q51 : Probe) (q52 : NSA.Obj.El (Arr q51.obj q50.obj))
                                                                   (q53 : NSA.Obj.El q51.obj → NSA.Obj.El q45) (q54 : Plot q53) => plot_val (Plot.app (q37 q39 q51) q54) :); (@plot_fun q50 (fun i => NSA.Obj.El q45) (fun i x => q30.Arr q56
                                                                   (q13 q43 x).wire) q15 q15 (fun i => instLawElInternalSpaceDyn q45) (fun i x => q30.arrLaw q56 (q13 q43 x).wire) (fun i i_1 => (q28 q40 i_1).val) q55 :) :);
                                                                   have q59 := (@Descends.tuple _ _ _ _ (q19 (ieval q23 q41)) _ _ _ q48 (fun (q49 : Probe) => q33 (ieval q36 q39) q49) q58 :); have q60 := (q19 (ieval q23 q41) :);
                                                                   let q61 := (Obj.pi fun i => q13 q43 i :); have q62 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi (q24 q41)) (@Descends.hom_tuple G kx C q45 (q19
                                                                   (ieval q23 q41)) q46 _ _ q48 (fun (q49 : Probe) => q33 (ieval q36 q39) q49) q58) :); have q65 := (fun (q63 : NSA.Obj.El q45) => @hom G kx C q46 (q13 q43 q63) (q24 q41 q63)
                                                                   (q28 q40 q63) :); have q66 := (@congrArg _ (Hom q46 q61) _ _ Hom.pi (funext q65) :); have q67 := (congrFun' (@congrArg _ (Hom q46 q61 → Prop) _ _ Eq q66) (Hom.pi
                                                                   (q24 q41)) :); have q68 := (Eq.mpr (_root_.id q62) (of_eq_true (Eq.trans q67 (@eq_self _ _))) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.pi
                                                                   (q24 q41)) q59 q68 :) :); have q71 := (@Knobs.Coherent.legal_tuple _ (@Sig.coherent G kx) q35 :); have q72 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q35)
                                                                   (plot_id q35) :); have q73 := (Plot.app (@legal_ieval_const q31.obj q26.obj q32 q35) q72 :); have q74 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q35) q73 :);
                                                                   have q75 := (Plot.app (@legal_ieval_const q22.obj q17.obj q23 q35) q74 :); have q76 := (Plot.app (@legal_ieval_const q17.obj q11.obj q18 q35) q75 :); have q77 := (Plot.app
                                                                   (@legal_ieval_const q11.obj q6.obj q12 q35) q76 :); have q78 := (Plot.app (@Obj.legal_wire G kx C q35) (Plot.app (Plot.asLegal q9 q35) q77) :); have q79 := (Plot.app
                                                                   (@legal_ieval_const q6.obj q2.obj q7 q35) q77 :); have q80 := (Plot.app (Plot.app q71 q78) (Plot.app (Plot.asLegal q5 q35) q79) :); have q83 := (fun
                                                                   (q81 : NSA.Obj.El q35.obj) => have q82 := (q19 (ieval q23 (ieval q27 (ieval q32 (ieval q36 q81)))) :); (@Sig.arity _ kx _ q82 :) :);
                                                                   have q84 := (@Plot.app _ _ _ _ _ _ _ _ q80 q83 (@plot_proof q35 _ q83) :); have q96 := (fun (q85 : Probe) (q86 : NSA.Obj.El (Arr q85.obj q35.obj))
                                                                   (q87 : (j : NSA.Obj.El q85.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 (ieval q86 j)))))))))) (q88 : Plot q87) =>
                                                                   have q89 := (Plot.app (@legal_ieval_const q85.obj q35.obj q86 q85) (plot_id q85) :); have q90 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q85) q89 :);
                                                                   have q91 := (Plot.app (@legal_ieval_const q31.obj q26.obj q32 q85) q90 :); have q92 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q85) q91 :); have q93 := (Plot.app
                                                                   (@legal_ieval_const q22.obj q17.obj q23 q85) q92 :); have q94 := (Plot.app (@legal_ieval_const q17.obj q11.obj q18 q85) q93 :); have q95 := (Plot.app (Plot.app
                                                                   (Plot.asLegal q14 q85) q94) q88 :); (Plot.app (@Obj.legal_wire G kx C q85) q95 :) :); let q97 := (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23
                                                                   (ieval q27 (ieval q32 (ieval q36 i)))))))) :); have q98 := (@plot_fun q35 q97 (fun i x => q30.Wire) q15 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))))) (fun i x => q30.wireLaw) (fun i i_1 => (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                   (ieval q36 i))))) i_1).wire) q96 :); have q107 := (fun (q99 : Probe) (q100 : NSA.Obj.El (Arr q99.obj q35.obj)) (q101 : (j : NSA.Obj.El q99.obj) → NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 (ieval q100 j)))))))))) (q102 : Plot q101) => have q103 := (Plot.app
                                                                   (@legal_ieval_const q99.obj q35.obj q100 q99) (plot_id q99) :); have q104 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q99) q103 :); have q105 := (Plot.app
                                                                   (@legal_ieval_const q31.obj q26.obj q32 q99) q104 :); have q106 := (Plot.app (Plot.app (Plot.asLegal q29 q99) q105) q102 :); (plot_val q106 :) :);
                                                                   have q108 := (@plot_fun q35 q97 (fun i x => q30.Arr (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))).wire (q13 (ieval q18 (ieval q23 (ieval q27
                                                                   (ieval q32 (ieval q36 i))))) x).wire) q15 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i)))))))))
                                                                   (fun i x => q30.arrLaw (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))).wire (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                   (ieval q36 i))))) x).wire) (fun i i_1 => (q28 (ieval q32 (ieval q36 i)) i_1).val) q107 :); (@plot_subtype_mk _ (fun i => q30.Arr (q8 (ieval q12 (ieval q18 (ieval q23
                                                                   (ieval q27 (ieval q32 (ieval q36 i))))))).wire (Obj.pi fun i_1 => q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))) i_1).wire) q15 (fun i => q30.arrLaw (q8
                                                                   (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))).wire (Obj.pi fun i_1 => q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32
                                                                   (ieval q36 i))))) i_1).wire) (fun i u => ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))))) (Obj.pi fun i_1 => q13 (ieval q18
                                                                   (ieval q23 (ieval q27 (ieval q32 (ieval q36 i))))) i_1) u), Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32 (ieval q36 i))))) (fun i => Knobs.tuple fun i_1 => (q28
                                                                   (ieval q32 (ieval q36 i)) i_1).val) q70 (Plot.app (Plot.app q84 q98) q108) :) :); have q164 := (fun (q139 : NSA.Obj.El q31.obj) (q140 : Legal (q28 (ieval q32 q139))) =>
                                                                   have q143 := (fun (q141 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))))))) => @desc G kx C (q8 (ieval q12 (ieval q18 (ieval q23
                                                                   (ieval q27 (ieval q32 q139)))))) (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))) q141) (q24 (ieval q27 (ieval q32 q139)) q141) (q28 (ieval q32 q139) q141) :);
                                                                   have q152 := (fun (q145 : Probe) => have q150 := (fun (q146 : Probe) (q147 : NSA.Obj.El (Arr q146.obj q145.obj)) (q148 : NSA.Obj.El q146.obj → NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))))))) (q149 : Plot q148) => plot_val (Plot.app (q140 q146) q149) :); (@plot_fun q145 (fun i => NSA.Obj.El (q4
                                                                   (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))))))) (fun i x => q30.Arr (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))))).wire
                                                                   (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))) x).wire) q15 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27
                                                                   (ieval q32 q139)))))))) (fun i x => q30.arrLaw (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))))).wire (q13 (ieval q18 (ieval q23 (ieval q27
                                                                   (ieval q32 q139)))) x).wire) (fun i i_1 => (q28 (ieval q32 q139) i_1).val) q150 :) :); have q153 := (@Descends.tuple _ _ _ _ (q19 (ieval q23 (ieval q27
                                                                   (ieval q32 q139)))) _ _ _ q143 (fun (q144 : Probe) => q33 q139 q144) q152 :); have q154 := (q19 (ieval q23 (ieval q27 (ieval q32 q139))) :);
                                                                   have q155 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi (q24 (ieval q27 (ieval q32 q139)))) (@Descends.hom_tuple G kx C _ (q19 (ieval q23 (ieval q27
                                                                   (ieval q32 q139)))) _ _ _ q143 (fun (q144 : Probe) => q33 q139 q144) q152) :); have q158 := (fun (q156 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27
                                                                   (ieval q32 q139)))))))) => @hom G kx C (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))))) (q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))) q156)
                                                                   (q24 (ieval q27 (ieval q32 q139)) q156) (q28 (ieval q32 q139) q156) :); have q159 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139))))))
                                                                   (Obj.pi fun i => q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))) i)) _ _ Hom.pi (funext q158) :); have q160 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18
                                                                   (ieval q23 (ieval q27 (ieval q32 q139)))))) (Obj.pi fun i => q13 (ieval q18 (ieval q23 (ieval q27 (ieval q32 q139)))) i) → Prop) _ _ Eq q159 :); have q161 := (congrFun' q160
                                                                   (Hom.pi (q24 (ieval q27 (ieval q32 q139)))) :); have q162 := (Eq.mpr (_root_.id q155) (of_eq_true (Eq.trans q161 (@eq_self _ _))) :); (@Exists.intro _ (fun h =>
                                                                   Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32 q139)))) q153 q162 :) :); (@plot_fun q31 (fun i => Legal (q28 (ieval q32 i))) (fun i x =>
                                                                   { u // ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 i)))))) (Obj.pi fun i_1 => q13 (ieval q18 (ieval q23 (ieval q27
                                                                       (ieval q32 i)))) i_1) u), Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32 i))) }) q21 q15 (fun i => instLawTrivialSpaceUnit (Legal (q28 (ieval q32 i)))) (fun i x =>
                                                                   instLawSubtype fun u => ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 (ieval q32 i)))))) (Obj.pi fun i_1 => q13 (ieval q18 (ieval q23 (ieval q27
                                                                   (ieval q32 i)))) i_1) u), Descends.hom h = Hom.pi (q24 (ieval q27 (ieval q32 i)))) (fun i hp => ⟨Knobs.tuple fun i_1 => (q28 (ieval q32 i) i_1).val, q164 i hp⟩) q138 :) :);
                                                                   have q192 := (fun (q167 : NSA.Obj.El q26.obj) (q168 : Legal (q13 (ieval q18 (ieval q23 (ieval q27 q167))))) (q169 : Legal (q28 q167)) => have q172 := (fun (q170 : NSA.Obj.El
                                                                   (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))))) => @desc G kx C (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))) (q13 (ieval q18 (ieval q23
                                                                   (ieval q27 q167))) q170) (q24 (ieval q27 q167) q170) (q28 q167 q170) :); have q181 := (fun (q174 : Probe) => have q179 := (fun (q175 : Probe) (q176 : NSA.Obj.El
                                                                   (Arr q175.obj q174.obj)) (q177 : NSA.Obj.El q175.obj → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))))) (q178 : Plot q177) => plot_val
                                                                   (Plot.app (q169 q175) q178) :); (@plot_fun q174 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))))) (fun i x => q30.Arr (q8 (ieval q12
                                                                   (ieval q18 (ieval q23 (ieval q27 q167))))).wire (q13 (ieval q18 (ieval q23 (ieval q27 q167))) x).wire) q15 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12
                                                                   (ieval q18 (ieval q23 (ieval q27 q167))))))) (fun i x => q30.arrLaw (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))).wire (q13 (ieval q18 (ieval q23
                                                                   (ieval q27 q167))) x).wire) (fun i i_1 => (q28 q167 i_1).val) q179 :) :); have q182 := (@Descends.tuple _ _ _ _ (q19 (ieval q23 (ieval q27 q167))) _ _ _ q172 (fun
                                                                   (q173 : Probe) => q168 q173) q181 :); have q183 := (q19 (ieval q23 (ieval q27 q167)) :); have q184 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi (q24 (ieval q27 q167)))
                                                                   (@Descends.hom_tuple G kx C _ (q19 (ieval q23 (ieval q27 q167))) _ _ _ q172 (fun (q173 : Probe) => q168 q173) q181) :); have q187 := (fun (q185 : NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))))) => @hom G kx C (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))) (q13 (ieval q18 (ieval q23
                                                                   (ieval q27 q167))) q185) (q24 (ieval q27 q167) q185) (q28 q167 q185) :); have q188 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 q167))))) (Obj.pi
                                                                   fun i => q13 (ieval q18 (ieval q23 (ieval q27 q167))) i)) _ _ Hom.pi (funext q187) :); have q189 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 (ieval q23
                                                                   (ieval q27 q167))))) (Obj.pi fun i => q13 (ieval q18 (ieval q23 (ieval q27 q167))) i) → Prop) _ _ Eq q188 :); have q190 := (Eq.trans (congrFun' q189 (Hom.pi (q24
                                                                   (ieval q27 q167)))) (@eq_self _ _) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.pi (q24 (ieval q27 q167))) q182 (Eq.mpr (_root_.id q184) (of_eq_true q190)) :) :);
                                                                   (@plot_fun q26 (fun i => Legal (q13 (ieval q18 (ieval q23 (ieval q27 i))))) (fun i x => Legal
                                                                   (q28 i) → { u // ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 (ieval q27 i))))) (Obj.pi fun i_1 => q13 (ieval q18 (ieval q23
                                                                                 (ieval q27 i))) i_1) u), Descends.hom h = Hom.pi (q24 (ieval q27 i)) }) q21 (Space.hom q21 q15) (fun i => instLawTrivialSpaceUnit (Legal (q13 (ieval q18
                                                                   (ieval q23 (ieval q27 i)))))) (fun i x => instLawForallHom) (fun i hA hp => ⟨Knobs.tuple fun i_1 => (q28 i i_1).val, q192 i hA hp⟩) q166 :) :); have q222 := (fun
                                                                   (q196 : NSA.Obj.El q22.obj) (q197 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 q196)))))) → Spell (q24 q196 i)) (q198 : Legal (q13 (ieval q18
                                                                   (ieval q23 q196)))) (q199 : Legal q197) => have q202 := (fun (q200 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 q196)))))) => @desc G kx C (q8 (ieval q12
                                                                   (ieval q18 (ieval q23 q196)))) (q13 (ieval q18 (ieval q23 q196)) q200) (q24 q196 q200) (q197 q200) :); have q211 := (fun (q204 : Probe) => have q209 := (fun (q205 : Probe)
                                                                   (q206 : NSA.Obj.El (Arr q205.obj q204.obj)) (q207 : NSA.Obj.El q205.obj → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 q196)))))) (q208 : Plot q207) => plot_val
                                                                   (Plot.app (q199 q205) q208) :); (@plot_fun q204 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 q196)))))) (fun i x => q30.Arr (q8 (ieval q12 (ieval q18
                                                                   (ieval q23 q196)))).wire (q13 (ieval q18 (ieval q23 q196)) x).wire) q15 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 q196))))))
                                                                   (fun i x => q30.arrLaw (q8 (ieval q12 (ieval q18 (ieval q23 q196)))).wire (q13 (ieval q18 (ieval q23 q196)) x).wire) (fun i i_1 => (q197 i_1).val) q209 :) :);
                                                                   have q212 := (@Descends.tuple _ _ _ _ (q19 (ieval q23 q196)) _ _ _ q202 (fun (q203 : Probe) => q198 q203) q211 :); have q213 := (q19 (ieval q23 q196) :);
                                                                   have q214 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi (q24 q196)) (@Descends.hom_tuple G kx C _ (q19 (ieval q23 q196)) _ _ _ q202 (fun (q203 : Probe) =>
                                                                   q198 q203) q211) :); have q217 := (fun (q215 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 (ieval q23 q196)))))) => @hom G kx C (q8 (ieval q12 (ieval q18
                                                                   (ieval q23 q196)))) (q13 (ieval q18 (ieval q23 q196)) q215) (q24 q196 q215) (q197 q215) :); have q218 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 (ieval q23 q196))))
                                                                   (Obj.pi fun i => q13 (ieval q18 (ieval q23 q196)) i)) _ _ Hom.pi (funext q217) :); have q219 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 (ieval q23 q196)))) (Obj.pi
                                                                   fun i => q13 (ieval q18 (ieval q23 q196)) i) → Prop) _ _ Eq q218 :); have q220 := (Eq.trans (congrFun' q219 (Hom.pi (q24 q196))) (@eq_self _ _) :); (@Exists.intro _
                                                                   (fun h => Descends.hom h = Hom.pi (q24 q196)) q212 (Eq.mpr (_root_.id q214) (of_eq_true q220)) :) :); (@plot_fun q22 (fun i => (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                   (ieval q18 (ieval q23 i)))))) → Spell (q24 i i_1)) (fun i x => Legal (q13 (ieval q18
                                                                   (ieval q23 i))) → Legal x → { u // ∃ (h : Descends (q8 (ieval q12 (ieval q18 (ieval q23 i)))) (Obj.pi fun i_1 => q13 (ieval q18
                                                                                                   (ieval q23 i)) i_1) u), Descends.hom h = Hom.pi (q24 i) }) (Space.hom q15 q15) q195 (fun i => instLawForallHom) (fun i x => instLawForallHom)
                                                                   (fun i p hA hp => ⟨Knobs.tuple fun i_1 => (p i_1).val, q222 i p hA hp⟩) q194 :) :); have q254 := (fun
                                                                   (q226 : NSA.Obj.El q17.obj) {q227 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 q226))))) → Hom (q8 (ieval q12 (ieval q18 q226))) (q13
                                                                   (ieval q18 q226) i)} (q228 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 q226))))) → Spell (q227 i)) (q229 : Legal (q13 (ieval q18 q226))) (q230 : Legal q228) =>
                                                                   have q233 := (fun (q231 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 q226))))) => @desc G kx C (q8 (ieval q12 (ieval q18 q226))) (q13 (ieval q18 q226) q231) (q227 q231)
                                                                   (q228 q231) :); have q242 := (fun (q235 : Probe) => have q240 := (fun (q236 : Probe) (q237 : NSA.Obj.El (Arr q236.obj q235.obj)) (q238 : NSA.Obj.El q236.obj → NSA.Obj.El (q4
                                                                   (ieval q7 (ieval q12 (ieval q18 q226))))) (q239 : Plot q238) => plot_val (Plot.app (q230 q236) q239) :); (@plot_fun q235 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                   (ieval q18 q226))))) (fun i x => q30.Arr (q8 (ieval q12 (ieval q18 q226))).wire (q13 (ieval q18 q226) x).wire) q15 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 q226))))) (fun i x => q30.arrLaw (q8 (ieval q12 (ieval q18 q226))).wire (q13 (ieval q18 q226) x).wire) (fun i i_1 => (q228 i_1).val) q240 :) :);
                                                                   have q243 := (@Descends.tuple _ _ _ _ (q19 q226) _ _ _ q233 (fun (q234 : Probe) => q229 q234) q242 :); have q244 := (@Descends.hom_tuple _ _ _ _ (q19 q226) _ _ _ q233 (fun
                                                                   (q234 : Probe) => q229 q234) q242 :); have q245 := (q19 q226 :); have q246 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi q227) q244 :); have q249 := (fun
                                                                   (q247 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q18 q226))))) => @hom G kx C (q8 (ieval q12 (ieval q18 q226))) (q13 (ieval q18 q226) q247) (q227 q247) (q228 q247) :);
                                                                   have q250 := (@congrArg _ (Hom (q8 (ieval q12 (ieval q18 q226))) (Obj.pi fun i => q13 (ieval q18 q226) i)) _ _ Hom.pi (funext q249) :); have q251 := (@congrArg _ (Hom (q8
                                                                   (ieval q12 (ieval q18 q226))) (Obj.pi fun i => q13 (ieval q18 q226) i) → Prop) _ _ Eq q250 :); have q252 := (Eq.trans (congrFun' q251 (Hom.pi q227)) (@eq_self _ _) :);
                                                                   (@Exists.intro _ (fun h => Descends.hom h = Hom.pi q227) q243 (Eq.mpr (_root_.id q246) (of_eq_true q252)) :) :); (@plot_fun q17 (fun i => (i_1 : NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 (ieval q18 i))))) → Hom (q8 (ieval q12 (ieval q18 i))) (q13 (ieval q18 i) i_1)) (fun i x => (p : (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                   (ieval q18 i))))) → Spell (x i_1)) → Legal (q13
                                                                   (ieval q18 i)) → Legal p → { u // ∃ (h : Descends (q8 (ieval q12 (ieval q18 i))) (Obj.pi fun i_1 => q13 (ieval q18 i) i_1) u), Descends.hom h = Hom.pi x })
                                                                   (Space.hom q15 C.zoneSpace) q225 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {v} p hA hp => ⟨Knobs.tuple fun i_1 =>
                                                                   (p i_1).val, q254 i p hA hp⟩) q224 :) :); have q287 := (fun (q258 : NSA.Obj.El q11.obj) [q259 : Scale.Small G (q4 (ieval q7
                                                                   (ieval q12 q258)))] {q260 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q12 q258)))) → Hom (q8 (ieval q12 q258)) (q13 q258 i)} (q261 : (i : NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 q258)))) → Spell (q260 i)) (q262 : Legal (q13 q258)) (q263 : Legal q261) => have q266 := (fun (q264 : NSA.Obj.El (q4 (ieval q7 (ieval q12 q258)))) => @desc G kx C
                                                                   (q8 (ieval q12 q258)) (q13 q258 q264) (q260 q264) (q261 q264) :); have q275 := (fun (q268 : Probe) => have q273 := (fun (q269 : Probe) (q270 : NSA.Obj.El
                                                                   (Arr q269.obj q268.obj)) (q271 : NSA.Obj.El q269.obj → NSA.Obj.El (q4 (ieval q7 (ieval q12 q258)))) (q272 : Plot q271) => plot_val (Plot.app (q263 q269) q272) :);
                                                                   (@plot_fun q268 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12 q258)))) (fun i x => q30.Arr (q8 (ieval q12 q258)).wire (q13 q258 x).wire) q15 q15 (fun i =>
                                                                   instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 q258)))) (fun i x => q30.arrLaw (q8 (ieval q12 q258)).wire (q13 q258 x).wire) (fun i i_1 => (q261 i_1).val) q273 :) :);
                                                                   have q276 := (@Descends.tuple _ _ _ _ q259 _ _ _ q266 (fun (q267 : Probe) => q262 q267) q275 :); have q277 := (@Descends.hom_tuple _ _ _ _ q259 _ _ _ q266 (fun
                                                                   (q267 : Probe) => q262 q267) q275 :); have q278 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.pi q260) q277 :); have q281 := (fun (q279 : NSA.Obj.El (q4 (ieval q7
                                                                   (ieval q12 q258)))) => @hom G kx C (q8 (ieval q12 q258)) (q13 q258 q279) (q260 q279) (q261 q279) :); have q282 := (@congrArg _ (Hom (q8 (ieval q12 q258)) (Obj.pi fun i =>
                                                                   q13 q258 i)) _ _ Hom.pi (funext q281) :); have q283 := (@congrArg _ (Hom (q8 (ieval q12 q258)) (Obj.pi fun i => q13 q258 i) → Prop) _ _ Eq q282 :); have q284 := (@eq_self
                                                                   (Hom (q8 (ieval q12 q258)) (Obj.pi fun i => q13 q258 i)) (Hom.pi fun i => q260 i) :); have q285 := (of_eq_true (Eq.trans (congrFun' q283 (Hom.pi q260)) q284) :);
                                                                   (@Exists.intro _ (fun h => Descends.hom h = Hom.pi q260) q276 (Eq.mpr (_root_.id q278) q285) :) :); (@plot_fun q11 (fun i => Scale.Small G (q4 (ieval q7 (ieval q12 i))))
                                                                   (fun i x => {v : (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 i)))) → Hom (q8 (ieval q12 i)) (q13 i i_1)} → (p : (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 i)))) → Spell
                                                                   (v i_1)) → Legal (q13 i) → Legal p → { u // ∃ (h : Descends (q8 (ieval q12 i)) (Obj.pi fun i_1 => q13 i i_1) u), Descends.hom h = Hom.pi v }) q21 q257 (fun i =>
                                                                   instLawTrivialSpaceUnit (Scale.Small G (q4 (ieval q7 (ieval q12 i))))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4 (ieval q7 (ieval q12 i)))] {v} p hA hp =>
                                                                   ⟨Knobs.tuple fun i_1 => (p i_1).val, q287 i p hA hp⟩) q256 :) :); (@plot_fun q6 (fun i => NSA.Obj.El (q4 (ieval q7 i)) → HX.Obj C) (fun i x => [inst : Scale.Small G (q4
                                                                   (ieval q7 i))] → {v : (i_1 : NSA.Obj.El (q4 (ieval q7 i))) → Hom (q8 i) (x i_1)} → (p : (i_1 : NSA.Obj.El (q4 (ieval q7 i))) → Spell
                                                                   (v i_1)) → Legal x → Legal p → { u // ∃ (h : Descends (q8 i) (Obj.pi fun i => x i) u), Descends.hom h = Hom.pi v }) q16 q290 (fun i => instLawForallHom) (fun i x =>
                                                                   instLawForallHom) (fun i {A} [Scale.Small G (q4 (ieval q7 i))] {v} p hA hp => ⟨Knobs.tuple fun i_1 => (p i_1).val, q322 p hA hp⟩) q289 :) :); (@plot_fun q2 (fun i =>
                                                                   HX.Obj C) (fun i x => {A : NSA.Obj.El (q4 i) → HX.Obj C} → [inst : Scale.Small G (q4 i)] → {v : (i : NSA.Obj.El (q4 i)) → Hom x (A i)} → (p : (i : NSA.Obj.El (q4 i)) → Spell
                                                                   (v i)) → Legal A → Legal p → { u // ∃ (h : Descends x (Obj.pi fun i => A i) u), Descends.hom h = Hom.pi v }) q10 q325 (fun i => Obj.instLawProdInternalSpaceDynZoneSpace)
                                                                   (fun i x => instLawForallHom) (fun i {X} {A} [Scale.Small G (q4 i)] {v} p hA hp => ⟨Knobs.tuple fun i => (p i).val, q322 p hA hp⟩) q324 :) :);
                                                                   (@plot_fun q1 (fun i => Obj) (fun i x =>
                                                                      {X : HX.Obj C} → {A : NSA.Obj.El x → HX.Obj C} → [inst : Scale.Small G x] → {v : (i : NSA.Obj.El x) → Hom X (A i)} → (p : (i : NSA.Obj.El x) → Spell
                                                                      (v i)) → Legal A → Legal p → { u // ∃ (h : Descends X (Obj.pi fun i => A i) u), Descends.hom h = Hom.pi v }) (internalSpace Dyn) (Space.hom q10 q325) (fun i =>
                                                                      instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i {I} {X} {A} [Scale.Small G I] {v} p hA hp => ⟨Knobs.tuple fun i =>
                                                                      (p i).val, q322 p hA hp⟩) q327 :))

set_option maxRecDepth 100000 in
theorem legal_block : Legal (@block G kx C) := by unfold block; (set_option backward.isDefEq.respectTransparency false in
                                                                          let q10 := internalSpace Dyn
                                                                          let q11 := Space.hom q10 (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))
                                                                          let q20 := trivialSpace Unit
                                                                          let q29 := kx.toKnobs
                                                                          let q224 := Space.hom q20 (Space.hom q20 q10)
                                                                          let q256 := Space.hom q20 q224
                                                                          let q288 := Space.hom (Space.hom q10 q10) q256
                                                                          let q322 := Space.hom (Space.hom q10 C.zoneSpace) q288
                                                                          let q356 := Space.hom q20 q322
                                                                          have q390 := fun {q357 : Obj} {q358 : NSA.Obj.El q357 → HX.Obj C} {q359 : NSA.Obj.El q357 → HX.Obj C} [q360 : Scale.Small G q357] {q361 : (i : NSA.Obj.El q357) → Hom (q358 i) (q359 i)} (q362 : (i : NSA.Obj.El q357) → Spell
                                                                            (q361 i)) (q363 : Legal q358) (q364 : Legal q359) (q365 : Legal q362) => have q368 := (fun (q366 : NSA.Obj.El q357) => @desc G kx C (q358 q366) (q359 q366)
                                                                            (q361 q366) (q362 q366) :); have q378 := (fun (q371 : Probe) => have q376 := (fun (q372 : Probe) (q373 : NSA.Obj.El (Arr q372.obj q371.obj))
                                                                            (q374 : NSA.Obj.El q372.obj → NSA.Obj.El q357) (q375 : Plot q374) => plot_val (Plot.app (q365 q372) q375) :); (@plot_fun q371 (fun i => NSA.Obj.El q357) (fun i x =>
                                                                            q29.Arr (q358 x).wire (q359 x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn q357) (fun i x => q29.arrLaw (q358 x).wire (q359 x).wire) (fun i i_1 =>
                                                                            (q362 i_1).val) q376 :) :); have q379 := (@Descends.block _ _ _ _ q360 _ _ _ q368 (fun (q369 : Probe) => q363 q369) (fun (q370 : Probe) => q364 q370) q378 :);
                                                                            have q380 := (@Descends.hom_block _ _ _ _ q360 _ _ _ q368 (fun (q369 : Probe) => q363 q369) (fun (q370 : Probe) => q364 q370) q378 :);
                                                                            have q381 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block q361) q380 :); have q384 := (fun (q382 : NSA.Obj.El q357) => @hom G kx C (q358 q382) (q359 q382)
                                                                            (q361 q382) (q362 q382) :); have q385 := (@congrArg _ (Hom (Obj.pi fun i => q358 i) (Obj.pi fun i => q359 i)) _ _ Hom.block (funext q384) :);
                                                                            have q386 := (@congrArg _ (Hom (Obj.pi fun i => q358 i) (Obj.pi fun i => q359 i) → Prop) _ _ Eq q385 :); have q387 := (@eq_self (Hom (Obj.pi fun i => q358 i)
                                                                            (Obj.pi fun i => q359 i)) (Hom.block fun i => q361 i) :); have q388 := (of_eq_true (Eq.trans (congrFun' q386 (Hom.block q361)) q387) :);
                                                                            (@Exists.intro _ (fun h => Descends.hom h = Hom.block q361) q379 (Eq.mpr (_root_.id q381) q388) :)
                                                                          let q393 := Space.hom q11 q356
                                                                          exact fun (q1 : Probe) => have q395 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                            have q392 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → NSA.Obj.El (q4 (ieval q7 j)) → HX.Obj C) (q9 : Plot q8) =>
                                                                            have q355 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q6.obj)) (q14 : (j : NSA.Obj.El q12.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q13 j))) → HX.Obj C)
                                                                            (q15 : Plot q14) => have q321 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj)) (q18 : ∀ (j : NSA.Obj.El q16.obj), Scale.Small G (q4 (ieval q7
                                                                            (ieval q13 (ieval q17 j))))) (q19 : Plot q18) => have q287 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q16.obj))
                                                                            (q23 : (j : NSA.Obj.El q21.obj) → (i : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 j)))))) → Hom (q8 (ieval q13 (ieval q17 (ieval q22 j))) i) (q14
                                                                            (ieval q17 (ieval q22 j)) i)) (q24 : Plot q23) => have q255 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q21.obj))
                                                                            (q27 : (j : NSA.Obj.El q25.obj) → (i : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 j))))))) → Spell (q23 (ieval q26 j) i))
                                                                            (q28 : Plot q27) => have q223 := (fun (q30 : Probe) (q31 : NSA.Obj.El (Arr q30.obj q25.obj)) (q32 : ∀ (j : NSA.Obj.El q30.obj), Legal (q8 (ieval q13 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 j))))))) (q33 : Plot q32) => have q193 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q30.obj))
                                                                            (q36 : ∀ (j : NSA.Obj.El q34.obj), Legal (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 j))))))) (q37 : Plot q36) => have q163 := (fun (q134 : Probe)
                                                                            (q135 : NSA.Obj.El (Arr q134.obj q34.obj)) (q136 : ∀ (j : NSA.Obj.El q134.obj), Legal (q27 (ieval q31 (ieval q35 (ieval q135 j))))) (q137 : NSA.Obj.El q134.obj) =>
                                                                            have q138 := (q18 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137))))) :); have q141 := (fun (q139 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))))))) => @desc G kx C (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q135 q137))))))) q139) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))) q139) (q23 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q135 q137)))) q139) (q27 (ieval q31 (ieval q35 (ieval q135 q137))) q139) :); have q143 := (fun (q142 : Probe) => q32 (ieval q35 (ieval q135 q137)) q142 :);
                                                                            have q152 := (fun (q145 : Probe) => have q150 := (fun (q146 : Probe) (q147 : NSA.Obj.El (Arr q146.obj q145.obj)) (q148 : NSA.Obj.El q146.obj → NSA.Obj.El (q4
                                                                            (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))))))) (q149 : Plot q148) => plot_val (Plot.app
                                                                            (q136 q137 q146) q149) :); (@plot_fun q145 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q135 q137)))))))))) (fun i x => q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137))))))) x).wire (q14 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))) x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))))))) (fun i x => q29.arrLaw (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q135 q137))))))) x).wire (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))) x).wire) (fun i i_1 => (q27 (ieval q31 (ieval q35
                                                                            (ieval q135 q137))) i_1).val) q150 :) :); have q153 := (@Descends.block _ _ _ _ q138 _ _ _ q141 q143 (fun (q144 : Probe) => q36 (ieval q135 q137) q144) q152 :);
                                                                            have q154 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137))))))
                                                                            (@Descends.hom_block G kx C _ q138 _ _ _ q141 q143 (fun (q144 : Probe) => q36 (ieval q135 q137) q144) q152) :); have q157 := (fun (q155 : NSA.Obj.El (q4 (ieval q7
                                                                            (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))))))) => @hom G kx C (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 (ieval q35 (ieval q135 q137))))))) q155) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))) q155) (q23 (ieval q26
                                                                            (ieval q31 (ieval q35 (ieval q135 q137)))) q155) (q27 (ieval q31 (ieval q35 (ieval q135 q137))) q155) :); have q158 := (@congrArg _ (Hom (Obj.pi fun i => q8
                                                                            (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137))))))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31
                                                                            (ieval q35 (ieval q135 q137)))))) i)) _ _ Hom.block (funext q157) :); have q159 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 (ieval q35 (ieval q135 q137))))))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q135 q137)))))) i) → Prop) _ _ Eq q158 :); have q160 := (congrFun' q159 (Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q135 q137)))))) :);
                                                                            have q161 := (Eq.mpr (_root_.id q154) (of_eq_true (Eq.trans q160 (@eq_self _ _))) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.block (q23 (ieval q26
                                                                            (ieval q31 (ieval q35 (ieval q135 q137)))))) q153 q161 :) :);
                                                                            have q164 : (∀ (q38 : Probe) (q39 : NSA.Obj.El (Arr q38.obj q34.obj)) (q40 : ∀ (j : NSA.Obj.El q38.obj), Legal (α := (i : NSA.Obj.El (q4 (ieval q7 (ieval q13
                                                                              (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 j)))))))))) → Spell (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q39 j)))) i)) (q27 (ieval q31
                                                                              (ieval q35 (ieval q39 j))))), Plot (α := fun (i : NSA.Obj.El q38.obj) => Legal (α := (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                              (ieval q31 (ieval q35 (ieval q39 i)))))))))) → Spell (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))) i_1)) (q27 (ieval q31 (ieval q35 (ieval q39 i)))))
                                                                              (S := q20) q40 → Plot (α := fun (i : NSA.Obj.El q38.obj) =>
                                                                              { u : q29.Arr (Obj.wire (C := C) (Obj.pi (I := q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))))) fun
                                                                                  (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))))))) => q8 (ieval q13 (ieval q17
                                                                                  (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) i_1)) (Obj.wire (C := C) (Obj.pi (I := q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22
                                                                                  (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))))) fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                                  (ieval q39 i)))))))))) => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) i_1)) // ∃ (h : Descends (Obj.pi (I := q4 (ieval q7
                                                                                  (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))))) fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22
                                                                                  (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))))))) => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) i_1)
                                                                                  (Obj.pi (I := q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))))) fun (i_1 : NSA.Obj.El (q4 (ieval q7
                                                                                  (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))))))) => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                                  (ieval q39 i)))))) i_1) u), Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))) }) (S := q10) fun (i : NSA.Obj.El q38.obj) =>
                                                                              ⟨Knobs.block fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))))))) => (q27 (ieval q31
                                                                              (ieval q35 (ieval q39 i))) i_1).val (p := fun (u : q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) i_1).wire
                                                                              (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) i_1).wire) => ∃ (h : Descends (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                              (ieval q31 (ieval q35 (ieval q39 i))))))) i_1) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) i_1) u), Descends.hom h = q23
                                                                              (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))) i_1), (fun (i : NSA.Obj.El q38.obj) => q163 q38 q39 q40 i) i⟩) := (fun (q38 : Probe) (q39 : NSA.Obj.El
                                                                            (Arr q38.obj q34.obj)) (q40 : ∀ (j : NSA.Obj.El q38.obj), Legal (q27 (ieval q31 (ieval q35 (ieval q39 j))))) (q41 : Plot q40) =>
                                                                            have q77 : (∀ (q42 : NSA.Obj.El q38.obj), ∃ (h : Descends (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                              (ieval q39 q42))))))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 q42)))))) i) (Knobs.block fun i => (q27 (ieval q31
                                                                              (ieval q35 (ieval q39 q42))) i).val)), Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q39 q42)))))) := (fun (q42 : NSA.Obj.El q38.obj) =>
                                                                            let q43 := (ieval q31 (ieval q35 (ieval q39 q42)) :); let q44 := (ieval q26 q43 :); let q45 := (ieval q22 q44 :); let q47 := (ieval q17 q45 :);
                                                                            let q48 := (ieval q13 q47 :); let q49 := (q4 (ieval q7 q48) :); have q51 := (fun (q46 : NSA.Obj.El q49) => @desc G kx C (q8 q48 q46) (q14 q47 q46) (q23 q44 q46)
                                                                            (q27 q43 q46) :); have q53 := (fun (q52 : Probe) => q32 (ieval q35 (ieval q39 q42)) q52 :); let q61 := (fun i => (q27 q43 i).val :); have q63 := (fun
                                                                            (q55 : Probe) => have q60 := (fun (q56 : Probe) (q57 : NSA.Obj.El (Arr q56.obj q55.obj)) (q58 : NSA.Obj.El q56.obj → NSA.Obj.El q49) (q59 : Plot q58) => plot_val
                                                                            (Plot.app (q40 q42 q56) q59) :); (@plot_fun q55 (fun i => NSA.Obj.El q49) (fun i x => q29.Arr (q8 q48 x).wire (q14 q47 x).wire) q10 q10 (fun i =>
                                                                            instLawElInternalSpaceDyn q49) (fun i x => q29.arrLaw (q8 q48 x).wire (q14 q47 x).wire) (fun i => q61) q60 :) :); have q64 := (@Descends.block _ _ _ _
                                                                            (q18 q45) _ _ _ q51 q53 (fun (q54 : Probe) => q36 (ieval q39 q42) q54) q63 :); have q65 := (q18 q45 :); let q66 := (Obj.pi fun i => q8 q48 i :); let q67 := (Obj.pi
                                                                            fun i => q14 q47 i :); let q68 := (Hom.block (q23 q44) :); have q69 := (@congrArg _ Prop _ _ (fun _a => _a = q68) (@Descends.hom_block G kx C q49
                                                                            (q18 q45) _ _ q61 q51 q53 (fun (q54 : Probe) => q36 (ieval q39 q42) q54) q63) :); have q72 := (fun (q70 : NSA.Obj.El q49) => @hom G kx C (q8 q48 q70) (q14 q47 q70)
                                                                            (q23 q44 q70) (q27 q43 q70) :); have q73 := (@congrArg _ (Hom q66 q67) _ _ Hom.block (funext q72) :); have q74 := (congrFun' (@congrArg _
                                                                            (Hom q66 q67 → Prop) _ _ Eq q73) q68 :); have q75 := (Eq.mpr (_root_.id q69) (of_eq_true (Eq.trans q74 (@eq_self _ _))) :); (@Exists.intro _ (fun h =>
                                                                            Descends.hom h = q68) q64 q75 :) :); have q78 := (Plot.app (@legal_ieval_const q38.obj q34.obj q39 q38) (plot_id q38) :); have q79 := (Plot.app
                                                                            (@legal_ieval_const q34.obj q30.obj q35 q38) q78 :); have q80 := (Plot.app (@legal_ieval_const q30.obj q25.obj q31 q38) q79 :); have q81 := (Plot.app
                                                                            (@legal_ieval_const q25.obj q21.obj q26 q38) q80 :); have q82 := (Plot.app (@legal_ieval_const q21.obj q16.obj q22 q38) q81 :); have q83 := (Plot.app
                                                                            (@legal_ieval_const q16.obj q12.obj q17 q38) q82 :); have q84 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q38) q83 :); have q85 := (Plot.app
                                                                            (@legal_ieval_const q6.obj q2.obj q7 q38) q84 :); have q86 := (Plot.app (@Knobs.legal_block _ (@Sig.coherent G kx) q38) (Plot.app (Plot.asLegal q5 q38) q85) :);
                                                                            have q89 := (fun (q87 : NSA.Obj.El q38.obj) => have q88 := (q18 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 q87))))) :); (@Sig.arity _ kx _ q88 :) :);
                                                                            have q90 := (@Plot.app _ _ _ _ _ _ _ _ q86 q89 (@plot_proof q38 _ q89) :); have q104 := (fun (q91 : Probe) (q92 : NSA.Obj.El (Arr q91.obj q38.obj))
                                                                            (q93 : (j : NSA.Obj.El q91.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 (ieval q92 j)))))))))))
                                                                            (q94 : Plot q93) => have q95 := (Plot.app (@legal_ieval_const q91.obj q38.obj q92 q91) (plot_id q91) :); have q96 := (Plot.app
                                                                            (@legal_ieval_const q38.obj q34.obj q39 q91) q95 :); have q97 := (Plot.app (@legal_ieval_const q34.obj q30.obj q35 q91) q96 :); have q98 := (Plot.app
                                                                            (@legal_ieval_const q30.obj q25.obj q31 q91) q97 :); have q99 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q91) q98 :); have q100 := (Plot.app
                                                                            (@legal_ieval_const q21.obj q16.obj q22 q91) q99 :); have q101 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q91) q100 :); have q102 := (Plot.app
                                                                            (@legal_ieval_const q12.obj q6.obj q13 q91) q101 :); have q103 := (Plot.app (Plot.app (Plot.asLegal q9 q91) q102) q94 :); (Plot.app
                                                                            (@Obj.legal_wire G kx C q91) q103 :) :); let q105 := (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q39 i))))))))) :); have q106 := (@plot_fun q38 q105 (fun i x => q29.Wire) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                                                                            (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))))))) (fun i x => q29.wireLaw) (fun i i_1 => (q8 (ieval q13 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) i_1).wire) q104 :); have q119 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q38.obj))
                                                                            (q109 : (j : NSA.Obj.El q107.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 (ieval q108 j)))))))))))
                                                                            (q110 : Plot q109) => have q111 := (Plot.app (@legal_ieval_const q107.obj q38.obj q108 q107) (plot_id q107) :); have q112 := (Plot.app
                                                                            (@legal_ieval_const q38.obj q34.obj q39 q107) q111 :); have q113 := (Plot.app (@legal_ieval_const q34.obj q30.obj q35 q107) q112 :); have q114 := (Plot.app
                                                                            (@legal_ieval_const q30.obj q25.obj q31 q107) q113 :); have q115 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q107) q114 :); have q116 := (Plot.app
                                                                            (@legal_ieval_const q21.obj q16.obj q22 q107) q115 :); have q117 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q107) q116 :); have q118 := (Plot.app
                                                                            (Plot.app (Plot.asLegal q15 q107) q117) q110 :); (Plot.app (@Obj.legal_wire G kx C q107) q118 :) :); have q120 := (@plot_fun q38 q105 (fun i x => q29.Wire) q10
                                                                            (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))))))
                                                                            (fun i x => q29.wireLaw) (fun i i_1 => (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) i_1).wire) q119 :); have q130 := (fun
                                                                            (q121 : Probe) (q122 : NSA.Obj.El (Arr q121.obj q38.obj)) (q123 : (j : NSA.Obj.El q121.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 (ieval q35 (ieval q39 (ieval q122 j))))))))))) (q124 : Plot q123) => have q125 := (Plot.app (@legal_ieval_const q121.obj q38.obj q122 q121)
                                                                            (plot_id q121) :); have q126 := (Plot.app (@legal_ieval_const q38.obj q34.obj q39 q121) q125 :); have q127 := (Plot.app
                                                                            (@legal_ieval_const q34.obj q30.obj q35 q121) q126 :); have q128 := (Plot.app (@legal_ieval_const q30.obj q25.obj q31 q121) q127 :); have q129 := (Plot.app
                                                                            (Plot.app (Plot.asLegal q28 q121) q128) q124 :); (plot_val q129 :) :); have q131 := (@plot_fun q38 q105 (fun i x => q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) x).wire (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) x).wire) q10 q10
                                                                            (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))))))) (fun i x => q29.arrLaw
                                                                            (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) x).wire (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q39 i)))))) x).wire) (fun i i_1 => (q27 (ieval q31 (ieval q35 (ieval q39 i))) i_1).val) q130 :); have q132 := (Plot.app (Plot.app
                                                                            (Plot.app q90 q106) q120) q131 :); (@plot_subtype_mk _ (fun i => q29.Arr (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q39 i))))))) i_1).wire (Obj.pi fun i_1 => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) i_1).wire) q10 (fun i => q29.arrLaw
                                                                            (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i))))))) i_1).wire (Obj.pi fun i_1 => q14 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) i_1).wire) (fun i u => ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 (ieval q35 (ieval q39 i))))))) i_1) (Obj.pi fun i_1 => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35
                                                                            (ieval q39 i)))))) i_1) u), Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 (ieval q39 i)))))) (fun i => Knobs.block fun i_1 => (q27 (ieval q31
                                                                            (ieval q35 (ieval q39 i))) i_1).val) q77 q132 :) :); have q191 := (fun (q165 : NSA.Obj.El q34.obj) (q166 : Legal (q27 (ieval q31 (ieval q35 q165)))) =>
                                                                            have q167 := (q18 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165)))) :); have q170 := (fun (q168 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 (ieval q35 q165))))))))) => @desc G kx C (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165)))))) q168) (q14
                                                                            (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165))))) q168) (q23 (ieval q26 (ieval q31 (ieval q35 q165))) q168) (q27 (ieval q31
                                                                            (ieval q35 q165)) q168) :); have q180 := (fun (q173 : Probe) => have q178 := (fun (q174 : Probe) (q175 : NSA.Obj.El (Arr q174.obj q173.obj))
                                                                            (q176 : NSA.Obj.El q174.obj → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165))))))))) (q177 : Plot q176) =>
                                                                            plot_val (Plot.app (q166 q174) q177) :); (@plot_fun q173 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31
                                                                            (ieval q35 q165))))))))) (fun i x => q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165)))))) x).wire (q14 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 (ieval q35 q165))))) x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31
                                                                            (ieval q35 q165))))))))) (fun i x => q29.arrLaw (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165)))))) x).wire (q14 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 (ieval q35 q165))))) x).wire) (fun i i_1 => (q27 (ieval q31 (ieval q35 q165)) i_1).val) q178 :) :);
                                                                            have q181 := (@Descends.block _ _ _ _ q167 _ _ _ q170 (fun (q171 : Probe) => q32 (ieval q35 q165) q171) (fun (q172 : Probe) => q36 q165 q172) q180 :);
                                                                            have q182 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 q165))))) (@Descends.hom_block G kx C _ q167 _ _ _ q170 (fun
                                                                            (q171 : Probe) => q32 (ieval q35 q165) q171) (fun (q172 : Probe) => q36 q165 q172) q180) :); have q185 := (fun (q183 : NSA.Obj.El (q4 (ieval q7 (ieval q13
                                                                            (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165))))))))) => @hom G kx C (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31
                                                                            (ieval q35 q165)))))) q183) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165))))) q183) (q23 (ieval q26 (ieval q31 (ieval q35 q165))) q183) (q27
                                                                            (ieval q31 (ieval q35 q165)) q183) :); have q186 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31
                                                                            (ieval q35 q165)))))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165))))) i)) _ _ Hom.block (funext q185) :);
                                                                            have q187 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165)))))) i) (Obj.pi fun i => q14 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 (ieval q35 q165))))) i) → Prop) _ _ Eq q186 :); have q188 := (congrFun' q187 (Hom.block (q23 (ieval q26 (ieval q31
                                                                            (ieval q35 q165))))) :); have q189 := (Eq.mpr (_root_.id q182) (of_eq_true (Eq.trans q188 (@eq_self _ _))) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.block
                                                                            (q23 (ieval q26 (ieval q31 (ieval q35 q165))))) q181 q189 :) :); (@plot_fun q34 (fun i => Legal (q27 (ieval q31 (ieval q35 i)))) (fun i x =>
                                                                            { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 (ieval q35 i)))))) i_1) (Obj.pi fun i_1 => q14 (ieval q17
                                                                                (ieval q22 (ieval q26 (ieval q31 (ieval q35 i))))) i_1) u), Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 i)))) }) q20 q10 (fun i =>
                                                                            instLawTrivialSpaceUnit (Legal (q27 (ieval q31 (ieval q35 i))))) (fun i x => instLawSubtype fun u => ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 (ieval q35 i)))))) i_1) (Obj.pi fun i_1 => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31
                                                                            (ieval q35 i))))) i_1) u), Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 (ieval q35 i))))) (fun i hp => ⟨Knobs.block fun i_1 => (q27 (ieval q31
                                                                            (ieval q35 i)) i_1).val, q191 i hp⟩) q164 :) :); have q221 := (fun (q194 : NSA.Obj.El q30.obj) (q195 : Legal (q14 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))))) (q196 : Legal (q27 (ieval q31 q194))) => have q199 := (fun (q197 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))))))) => @desc G kx C (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194))))) q197) (q14 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))) q197) (q23 (ieval q26 (ieval q31 q194)) q197) (q27 (ieval q31 q194) q197) :); have q209 := (fun (q202 : Probe) => have q207 := (fun
                                                                            (q203 : Probe) (q204 : NSA.Obj.El (Arr q203.obj q202.obj)) (q205 : NSA.Obj.El q203.obj → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))))))) (q206 : Plot q205) => plot_val (Plot.app (q196 q203) q206) :); (@plot_fun q202 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 q194)))))))) (fun i x => q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194))))) x).wire (q14 (ieval q17
                                                                            (ieval q22 (ieval q26 (ieval q31 q194)))) x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))))))) (fun i x => q29.arrLaw (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194))))) x).wire (q14 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))) x).wire) (fun i i_1 => (q27 (ieval q31 q194) i_1).val) q207 :) :); have q210 := (@Descends.block _ _ _ _ (q18 (ieval q22 (ieval q26
                                                                            (ieval q31 q194)))) _ _ _ q199 (fun (q200 : Probe) => q32 q194 q200) (fun (q201 : Probe) => q195 q201) q209 :); have q211 := (q18 (ieval q22 (ieval q26
                                                                            (ieval q31 q194))) :); have q212 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block (q23 (ieval q26 (ieval q31 q194)))) (@Descends.hom_block G kx C _ (q18
                                                                            (ieval q22 (ieval q26 (ieval q31 q194)))) _ _ _ q199 (fun (q200 : Probe) => q32 q194 q200) (fun (q201 : Probe) => q195 q201) q209) :); have q215 := (fun
                                                                            (q213 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194)))))))) => @hom G kx C (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194))))) q213) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194)))) q213) (q23 (ieval q26 (ieval q31 q194)) q213) (q27 (ieval q31 q194) q213) :);
                                                                            have q216 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194))))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22
                                                                            (ieval q26 (ieval q31 q194)))) i)) _ _ Hom.block (funext q215) :); have q217 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 q194))))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 q194)))) i) → Prop) _ _ Eq q216 :); have q218 := (congrFun' q217 (Hom.block
                                                                            (q23 (ieval q26 (ieval q31 q194)))) :); have q219 := (Eq.mpr (_root_.id q212) (of_eq_true (Eq.trans q218 (@eq_self _ _))) :); (@Exists.intro _ (fun h =>
                                                                            Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 q194)))) q210 q219 :) :); (@plot_fun q30 (fun i => Legal (q14 (ieval q17 (ieval q22 (ieval q26
                                                                            (ieval q31 i)))))) (fun i x => Legal (q27 (ieval q31 i)) → { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26
                                                                                                                                           (ieval q31 i))))) i_1) (Obj.pi fun i_1 => q14 (ieval q17 (ieval q22 (ieval q26
                                                                                                                                           (ieval q31 i)))) i_1) u), Descends.hom h = Hom.block (q23 (ieval q26 (ieval q31 i))) }) q20
                                                                            (Space.hom q20 q10) (fun i => instLawTrivialSpaceUnit (Legal (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q31 i))))))) (fun i x => instLawForallHom) (fun i hB hp =>
                                                                            ⟨Knobs.block fun i_1 => (q27 (ieval q31 i) i_1).val, q221 i hB hp⟩) q193 :) :); have q253 := (fun (q225 : NSA.Obj.El q25.obj) (q226 : Legal (q8 (ieval q13
                                                                            (ieval q17 (ieval q22 (ieval q26 q225)))))) (q227 : Legal (q14 (ieval q17 (ieval q22 (ieval q26 q225))))) (q228 : Legal (q27 q225)) => have q231 := (fun
                                                                            (q229 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225))))))) => @desc G kx C (q8 (ieval q13 (ieval q17 (ieval q22
                                                                            (ieval q26 q225)))) q229) (q14 (ieval q17 (ieval q22 (ieval q26 q225))) q229) (q23 (ieval q26 q225) q229) (q27 q225 q229) :); have q241 := (fun (q234 : Probe) =>
                                                                            have q239 := (fun (q235 : Probe) (q236 : NSA.Obj.El (Arr q235.obj q234.obj)) (q237 : NSA.Obj.El q235.obj → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22
                                                                            (ieval q26 q225))))))) (q238 : Plot q237) => plot_val (Plot.app (q228 q235) q238) :); (@plot_fun q234 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17
                                                                            (ieval q22 (ieval q26 q225))))))) (fun i x => q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225)))) x).wire (q14 (ieval q17 (ieval q22
                                                                            (ieval q26 q225))) x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225))))))) (fun i x => q29.arrLaw
                                                                            (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225)))) x).wire (q14 (ieval q17 (ieval q22 (ieval q26 q225))) x).wire) (fun i i_1 =>
                                                                            (q27 q225 i_1).val) q239 :) :); have q242 := (@Descends.block _ _ _ _ (q18 (ieval q22 (ieval q26 q225))) _ _ _ q231 (fun (q232 : Probe) => q226 q232) (fun
                                                                            (q233 : Probe) => q227 q233) q241 :); have q243 := (q18 (ieval q22 (ieval q26 q225)) :); have q244 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block (q23
                                                                            (ieval q26 q225))) (@Descends.hom_block G kx C _ (q18 (ieval q22 (ieval q26 q225))) _ _ _ q231 (fun (q232 : Probe) => q226 q232) (fun (q233 : Probe) =>
                                                                            q227 q233) q241) :); have q247 := (fun (q245 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225))))))) => @hom G kx C (q8 (ieval q13
                                                                            (ieval q17 (ieval q22 (ieval q26 q225)))) q245) (q14 (ieval q17 (ieval q22 (ieval q26 q225))) q245) (q23 (ieval q26 q225) q245) (q27 q225 q245) :);
                                                                            have q248 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225)))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22
                                                                            (ieval q26 q225))) i)) _ _ Hom.block (funext q247) :); have q249 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 q225)))) i)
                                                                            (Obj.pi fun i => q14 (ieval q17 (ieval q22 (ieval q26 q225))) i) → Prop) _ _ Eq q248 :); have q250 := (congrFun' q249 (Hom.block (q23 (ieval q26 q225))) :);
                                                                            have q251 := (Eq.mpr (_root_.id q244) (of_eq_true (Eq.trans q250 (@eq_self _ _))) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.block (q23
                                                                            (ieval q26 q225))) q242 q251 :) :); (@plot_fun q25 (fun i => Legal (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))))) (fun i x => Legal (q14 (ieval q17
                                                                            (ieval q22 (ieval q26 i)))) → Legal (q27 i) → { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))) i_1) (Obj.pi fun i_1 =>
                                                                                                                              q14 (ieval q17 (ieval q22 (ieval q26 i))) i_1) u), Descends.hom h = Hom.block (q23 (ieval q26 i)) }) q20 q224
                                                                            (fun i => instLawTrivialSpaceUnit (Legal (q8 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))))) (fun i x => instLawForallHom) (fun i hA hB hp => ⟨Knobs.block
                                                                            fun i_1 => (q27 i i_1).val, q253 i hA hB hp⟩) q223 :) :); have q285 := (fun (q257 : NSA.Obj.El q21.obj) (q258 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17
                                                                            (ieval q22 q257)))))) → Spell (q23 q257 i)) (q259 : Legal (q8 (ieval q13 (ieval q17 (ieval q22 q257))))) (q260 : Legal (q14 (ieval q17 (ieval q22 q257))))
                                                                            (q261 : Legal q258) => have q264 := (fun (q262 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 q257)))))) => @desc G kx C (q8 (ieval q13 (ieval q17
                                                                            (ieval q22 q257))) q262) (q14 (ieval q17 (ieval q22 q257)) q262) (q23 q257 q262) (q258 q262) :); have q274 := (fun (q267 : Probe) => have q272 := (fun
                                                                            (q268 : Probe) (q269 : NSA.Obj.El (Arr q268.obj q267.obj)) (q270 : NSA.Obj.El q268.obj → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 q257))))))
                                                                            (q271 : Plot q270) => plot_val (Plot.app (q261 q268) q271) :); (@plot_fun q267 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 q257))))))
                                                                            (fun i x => q29.Arr (q8 (ieval q13 (ieval q17 (ieval q22 q257))) x).wire (q14 (ieval q17 (ieval q22 q257)) x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4
                                                                            (ieval q7 (ieval q13 (ieval q17 (ieval q22 q257)))))) (fun i x => q29.arrLaw (q8 (ieval q13 (ieval q17 (ieval q22 q257))) x).wire (q14 (ieval q17
                                                                            (ieval q22 q257)) x).wire) (fun i i_1 => (q258 i_1).val) q272 :) :); have q275 := (@Descends.block _ _ _ _ (q18 (ieval q22 q257)) _ _ _ q264 (fun (q265 : Probe) =>
                                                                            q259 q265) (fun (q266 : Probe) => q260 q266) q274 :); have q276 := (q18 (ieval q22 q257) :); have q277 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block
                                                                            (q23 q257)) (@Descends.hom_block G kx C _ (q18 (ieval q22 q257)) _ _ _ q264 (fun (q265 : Probe) => q259 q265) (fun (q266 : Probe) => q260 q266) q274) :);
                                                                            have q280 := (fun (q278 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 q257)))))) => @hom G kx C (q8 (ieval q13 (ieval q17 (ieval q22 q257))) q278)
                                                                            (q14 (ieval q17 (ieval q22 q257)) q278) (q23 q257 q278) (q258 q278) :); have q281 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17
                                                                            (ieval q22 q257))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 q257)) i)) _ _ Hom.block (funext q280) :); have q282 := (@congrArg _ (Hom (Obj.pi fun i => q8
                                                                            (ieval q13 (ieval q17 (ieval q22 q257))) i) (Obj.pi fun i => q14 (ieval q17 (ieval q22 q257)) i) → Prop) _ _ Eq q281 :); have q283 := (Eq.trans (congrFun' q282
                                                                            (Hom.block (q23 q257))) (@eq_self _ _) :); (@Exists.intro _ (fun h => Descends.hom h = Hom.block (q23 q257)) q275 (Eq.mpr (_root_.id q277) (of_eq_true q283)) :) :);
                                                                            (@plot_fun q21 (fun i => (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q22 i)))))) → Spell (q23 i i_1)) (fun i x => Legal (q8 (ieval q13 (ieval q17
                                                                            (ieval q22 i)))) → Legal (q14 (ieval q17 (ieval q22 i))) → Legal x → { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 (ieval q22 i))) i_1) (Obj.pi
                                                                                                                                                     fun i_1 => q14 (ieval q17 (ieval q22 i)) i_1) u), Descends.hom h = Hom.block (q23 i) })
                                                                            (Space.hom q10 q10) q256 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i p hA hB hp => ⟨Knobs.block fun i_1 =>
                                                                            (p i_1).val, q285 i p hA hB hp⟩) q255 :) :); have q319 := (fun
                                                                            (q289 : NSA.Obj.El q16.obj) {q290 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) → Hom (q8 (ieval q13 (ieval q17 q289)) i) (q14
                                                                            (ieval q17 q289) i)} (q291 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) → Spell (q290 i)) (q292 : Legal (q8 (ieval q13 (ieval q17 q289))))
                                                                            (q293 : Legal (q14 (ieval q17 q289))) (q294 : Legal q291) => have q297 := (fun (q295 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) => @desc G kx C (q8
                                                                            (ieval q13 (ieval q17 q289)) q295) (q14 (ieval q17 q289) q295) (q290 q295) (q291 q295) :); have q307 := (fun (q300 : Probe) => have q305 := (fun (q301 : Probe)
                                                                            (q302 : NSA.Obj.El (Arr q301.obj q300.obj)) (q303 : NSA.Obj.El q301.obj → NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) (q304 : Plot q303) => plot_val
                                                                            (Plot.app (q294 q301) q304) :); (@plot_fun q300 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) (fun i x => q29.Arr (q8 (ieval q13
                                                                            (ieval q17 q289)) x).wire (q14 (ieval q17 q289) x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) (fun i x =>
                                                                            q29.arrLaw (q8 (ieval q13 (ieval q17 q289)) x).wire (q14 (ieval q17 q289) x).wire) (fun i i_1 => (q291 i_1).val) q305 :) :); have q308 := (@Descends.block _ _ _ _
                                                                            (q18 q289) _ _ _ q297 (fun (q298 : Probe) => q292 q298) (fun (q299 : Probe) => q293 q299) q307 :); have q309 := (@Descends.hom_block _ _ _ _ (q18 q289) _ _ _ q297
                                                                            (fun (q298 : Probe) => q292 q298) (fun (q299 : Probe) => q293 q299) q307 :); have q310 := (q18 q289 :); have q311 := (@congrArg _ Prop _ _ (fun _a =>
                                                                            _a = Hom.block q290) q309 :); have q314 := (fun (q312 : NSA.Obj.El (q4 (ieval q7 (ieval q13 (ieval q17 q289))))) => @hom G kx C (q8 (ieval q13
                                                                            (ieval q17 q289)) q312) (q14 (ieval q17 q289) q312) (q290 q312) (q291 q312) :); have q315 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 q289)) i)
                                                                            (Obj.pi fun i => q14 (ieval q17 q289) i)) _ _ Hom.block (funext q314) :); have q316 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 (ieval q17 q289)) i) (Obj.pi
                                                                            fun i => q14 (ieval q17 q289) i) → Prop) _ _ Eq q315 :); have q317 := (Eq.trans (congrFun' q316 (Hom.block q290)) (@eq_self _ _) :); (@Exists.intro _ (fun h =>
                                                                            Descends.hom h = Hom.block q290) q308 (Eq.mpr (_root_.id q311) (of_eq_true q317)) :) :); (@plot_fun q16 (fun i => (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13
                                                                            (ieval q17 i))))) → Hom (q8 (ieval q13 (ieval q17 i)) i_1) (q14 (ieval q17 i) i_1)) (fun i x => (p : (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13
                                                                            (ieval q17 i))))) → Spell (x i_1)) → Legal (q8 (ieval q13 (ieval q17 i))) → Legal (q14
                                                                            (ieval q17 i)) → Legal p → { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 (ieval q17 i)) i_1) (Obj.pi fun i_1 => q14
                                                                                                           (ieval q17 i) i_1) u), Descends.hom h = Hom.block x }) (Space.hom q10 C.zoneSpace) q288 (fun i => instLawForallHom) (fun i x =>
                                                                            instLawForallHom) (fun i {v} p hA hB hp => ⟨Knobs.block fun i_1 => (p i_1).val, q319 i p hA hB hp⟩) q287 :) :); have q353 := (fun
                                                                            (q323 : NSA.Obj.El q12.obj) [q324 : Scale.Small G (q4 (ieval q7
                                                                            (ieval q13 q323)))] {q325 : (i : NSA.Obj.El (q4 (ieval q7 (ieval q13 q323)))) → Hom (q8 (ieval q13 q323) i) (q14 q323 i)} (q326 : (i : NSA.Obj.El (q4 (ieval q7
                                                                            (ieval q13 q323)))) → Spell (q325 i)) (q327 : Legal (q8 (ieval q13 q323))) (q328 : Legal (q14 q323)) (q329 : Legal q326) => have q332 := (fun (q330 : NSA.Obj.El (q4
                                                                            (ieval q7 (ieval q13 q323)))) => @desc G kx C (q8 (ieval q13 q323) q330) (q14 q323 q330) (q325 q330) (q326 q330) :); have q342 := (fun (q335 : Probe) =>
                                                                            have q340 := (fun (q336 : Probe) (q337 : NSA.Obj.El (Arr q336.obj q335.obj)) (q338 : NSA.Obj.El q336.obj → NSA.Obj.El (q4 (ieval q7 (ieval q13 q323))))
                                                                            (q339 : Plot q338) => plot_val (Plot.app (q329 q336) q339) :); (@plot_fun q335 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q13 q323)))) (fun i x => q29.Arr (q8
                                                                            (ieval q13 q323) x).wire (q14 q323 x).wire) q10 q10 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q13 q323)))) (fun i x => q29.arrLaw (q8
                                                                            (ieval q13 q323) x).wire (q14 q323 x).wire) (fun i i_1 => (q326 i_1).val) q340 :) :); have q343 := (@Descends.block _ _ _ _ q324 _ _ _ q332 (fun (q333 : Probe) =>
                                                                            q327 q333) (fun (q334 : Probe) => q328 q334) q342 :); have q344 := (@Descends.hom_block _ _ _ _ q324 _ _ _ q332 (fun (q333 : Probe) => q327 q333) (fun
                                                                            (q334 : Probe) => q328 q334) q342 :); have q345 := (@congrArg _ Prop _ _ (fun _a => _a = Hom.block q325) q344 :); have q348 := (fun (q346 : NSA.Obj.El (q4 (ieval q7
                                                                            (ieval q13 q323)))) => @hom G kx C (q8 (ieval q13 q323) q346) (q14 q323 q346) (q325 q346) (q326 q346) :); have q349 := (@congrArg _ (Hom (Obj.pi fun i => q8
                                                                            (ieval q13 q323) i) (Obj.pi fun i => q14 q323 i)) _ _ Hom.block (funext q348) :); have q350 := (@congrArg _ (Hom (Obj.pi fun i => q8 (ieval q13 q323) i) (Obj.pi
                                                                            fun i => q14 q323 i) → Prop) _ _ Eq q349 :); have q351 := (Eq.trans (congrFun' q350 (Hom.block q325)) (@eq_self _ _) :); (@Exists.intro _ (fun h =>
                                                                            Descends.hom h = Hom.block q325) q343 (Eq.mpr (_root_.id q345) (of_eq_true q351)) :) :); (@plot_fun q12 (fun i => Scale.Small G (q4 (ieval q7 (ieval q13 i))))
                                                                            (fun i x => {v : (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q13 i)))) → Hom (q8 (ieval q13 i) i_1) (q14 i i_1)} → (p : (i_1 : NSA.Obj.El (q4 (ieval q7
                                                                            (ieval q13 i)))) → Spell (v i_1)) → Legal (q8 (ieval q13 i)) → Legal
                                                                            (q14 i) → Legal p → { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 (ieval q13 i) i_1) (Obj.pi fun i_1 => q14 i i_1) u), Descends.hom h = Hom.block v }) q20 q322
                                                                            (fun i => instLawTrivialSpaceUnit (Scale.Small G (q4 (ieval q7 (ieval q13 i))))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4 (ieval q7
                                                                            (ieval q13 i)))] {v} p hA hB hp => ⟨Knobs.block fun i_1 => (p i_1).val, q353 i p hA hB hp⟩) q321 :) :); (@plot_fun q6 (fun i => NSA.Obj.El (q4
                                                                            (ieval q7 i)) → HX.Obj C) (fun i x => [inst : Scale.Small G (q4
                                                                            (ieval q7 i))] → {v : (i_1 : NSA.Obj.El (q4 (ieval q7 i))) → Hom (q8 i i_1) (x i_1)} → (p : (i_1 : NSA.Obj.El (q4 (ieval q7 i))) → Spell (v i_1)) → Legal
                                                                            (q8 i) → Legal x → Legal p → { u // ∃ (h : Descends (Obj.pi fun i_1 => q8 i i_1) (Obj.pi fun i => x i) u), Descends.hom h = Hom.block v }) q11 q356 (fun i =>
                                                                            instLawForallHom) (fun i x => instLawForallHom) (fun i {B} [Scale.Small G (q4 (ieval q7 i))] {v} p hA hB hp => ⟨Knobs.block fun i_1 =>
                                                                            (p i_1).val, q390 p hA hB hp⟩) q355 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (q4 i) → HX.Obj C) (fun i x =>
                                                                            {B : NSA.Obj.El (q4 i) → HX.Obj C} → [inst : Scale.Small G (q4 i)] → {v : (i : NSA.Obj.El (q4 i)) → Hom (x i) (B i)} → (p : (i : NSA.Obj.El (q4 i)) → Spell
                                                                            (v i)) → Legal x → Legal B → Legal p → { u // ∃ (h : Descends (Obj.pi fun i => x i) (Obj.pi fun i => B i) u), Descends.hom h = Hom.block v }) q11 q393 (fun i =>
                                                                            instLawForallHom) (fun i x => instLawForallHom) (fun i {A B} [Scale.Small G (q4 i)] {v} p hA hB hp => ⟨Knobs.block fun i => (p i).val, q390 p hA hB hp⟩) q392 :) :);
                                                                            (@plot_fun q1 (fun i => Obj) (fun i x =>
                                                                               {A B : NSA.Obj.El x → HX.Obj C} → [inst : Scale.Small G x] → {v : (i : NSA.Obj.El x) → Hom (A i) (B i)} → (p : (i : NSA.Obj.El x) → Spell
                                                                               (v i)) → Legal A → Legal B → Legal p → { u // ∃ (h : Descends (Obj.pi fun i => A i) (Obj.pi fun i => B i) u), Descends.hom h = Hom.block v }) (internalSpace Dyn)
                                                                               (Space.hom q11 q393) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                               (fun i {I} {A B} [Scale.Small G I] {v} p hA hB hp => ⟨Knobs.block fun i => (p i).val, q390 p hA hB hp⟩) q395 :))

theorem legal_eval : Legal (@eval G kx C) := by unfold eval; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                  (legal_ofDesc J_3) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a))) (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a_3))
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => kx.arity)) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Obj.legal_wire J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4)
                                                  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a))) a_3)) (plot_proof fun i => Descends.eval (x_2 (ieval r_2 i)) (x_3 i))

theorem legal_single : Legal (@single G kx C) := by unfold single; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                      (Arr ↑J_1 ↑J)) (x_1 : ∀ (j : NSA.Obj.El ↑J_1), Scale.Small G (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1))
                                                      (x_2 : (j : NSA.Obj.El ↑J_2) → NSA.Obj.El (x (ieval r (ieval r_1 j))) → HX.Obj C) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2))
                                                      (x_3 : (j : NSA.Obj.El ↑J_3) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a_3 : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (Arr ↑J_4 ↑J_3))
                                                      (x_4 : ∀ (j : NSA.Obj.El ↑J_4), Legal (x_2 (ieval r_2 (ieval r_3 j)))) (a_4 : Plot x_4) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_move J_4) (Plot.app (Plot.app
                                                      (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                      (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                      (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun
                                                      (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app
                                                      (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app
                                                      (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                      (plot_id J_4)))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4)
                                                      (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun
                                                      (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x (ieval r
                                                      (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                      (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_single J_4) (Plot.app
                                                      (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                      (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => kx.arity)) (plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x
                                                      (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app (Obj.legal_wire J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app
                                                      (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
                                                      (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} [Scale.Small G I] (A : NSA.Obj.El I → HX.Obj C) (i : NSA.Obj.El I) (hA : Legal A) => Descends.single A i
                                                      ((fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} {A : NSA.Obj.El I → HX.Obj C} (hA : Legal A) (I_1 : Probe) => hA I_1) hA)) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i))
                                                      (x_4 i)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4)
                                                      (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
                                                      (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ofDesc J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                      (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app
                                                      (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El
                                                      (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app (Plot.app (Plot.asLegal a_2 J_5)
                                                      (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                      (Knobs.Coherent.legal_single J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => kx.arity)) (plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4))
                                                      (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app (Obj.legal_wire J_5) (Plot.app (Plot.app
                                                      (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app
                                                      (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
                                                      (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} [Scale.Small G I] (A : NSA.Obj.El I → HX.Obj C) (i : NSA.Obj.El I) (hA : Legal A) => Descends.single A i
                                                      ((fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} {A : NSA.Obj.El I → HX.Obj C} (hA : Legal A) (I_1 : Probe) => hA I_1) hA)) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i))
                                                      (x_4 i)))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => Descends.hom_single (x_4 i))

theorem legal_codiag : Legal (@codiag G kx C) := by unfold codiag; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_ofDesc J_2) (Plot.app
                                                      (Plot.app (Plot.app (Obj.legal_pi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1
                                                      (ieval r_1 i))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_2) (Plot.app (Plot.app (Plot.app
                                                      (Knobs.legal_codiag J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => kx.arity))
                                                      (Plot.app (Obj.legal_wire J_2) a_2))) (plot_proof fun i => Descends.codiag (x (ieval r (ieval r_1 i))) (x_2 i))
