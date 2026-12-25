-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

@[ext] structure Cut (E : Lab C) where
  val : ∀ w, (E.V w).Sub
  legal : Legal val

namespace Cut

instance : CoeFun E.Cut (fun _ => ∀ w, (E.V w).Sub) := ⟨val⟩
instance : Law E.Cut ((internalSpace Dyn.{0}).hom C.zoneSpace) := Law.pull val
instance : AllLegal E.Cut := ⟨fun x => x.legal⟩

theorem legal_mk : Legal (mk (E := E)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (w : NSA.Obj.El E.Ω) → Obj.Sub (E.V w)), Plot (α := fun i => (w : NSA.Obj.El E.Ω) → Obj.Sub (E.V w)) (S := Space.hom
    (internalSpace Dyn) C.zoneSpace) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Legal (x i)), Plot (α := fun i => Legal (x i)) (S := trivialSpace Unit) x_1 → Plot (α := fun i => Cut E) (S := Space.hom (internalSpace Dyn) C.zoneSpace) fun i =>
    { val := x i, legal := x_1 i } from fun I => plot_fun (α := fun i => (w : NSA.Obj.El E.Ω) → Obj.Sub (E.V w)) (β := fun i x => Legal x → Cut E) fun J r x a => plot_fun (α := fun i => Legal (x i)) (β := fun i x => Cut E)
    fun J_1 r x_1 a_1 => h J_1 (fun j => x (ieval r j)) (Plot.reindex (α := fun i => (w : NSA.Obj.El E.Ω) → Obj.Sub (E.V w)) a r) x_1 a_1
  refine fun I x hx l _hl => (?_ : Plot (α := fun i => Cut E) (S := Space.hom (internalSpace Dyn) C.zoneSpace) fun i => { val := x i, legal := l i }); exact hx
theorem legal_val : Legal (val (E := E)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Cut E), Plot x → Plot fun i => (x i).val from fun I => plot_fun fun J r x a => h J x a
  refine fun I x hx => (?_ : Plot fun i => (x i).val); exact hx

theorem eval_mk (x l) (w) : mk (E := E) x l w = x w := rfl

theorem injective : Function.Injective (val (E := E)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : Min E.Cut := ⟨fun x y => ⟨fun w => x w ⊓ y w, by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a))
                                                              (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance : Max E.Cut := ⟨fun x y => ⟨fun w => x w ⊔ y w, by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a))
                                                              (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance : LE E.Cut := ⟨fun x y => x.val ≤ y.val⟩
instance : LT E.Cut := ⟨fun x y => x.val < y.val⟩
instance : Lattice E.Cut := injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def (x y : E.Cut) : x ≤ y ↔ ∀ w, x w ≤ y w := .rfl

@[simp] theorem sup_val (x y : E.Cut) (w) : (x ⊔ y) w = x w ⊔ y w := rfl
@[simp] theorem inf_val (x y : E.Cut) (w) : (x ⊓ y) w = x w ⊓ y w := rfl

theorem legal_sup : Legal (· ⊔ · : E.Cut → _ → _) := by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := Space.hom (internalSpace Dyn) C.zoneSpace
                                                                  exact fun (q1 : Probe) => have q41 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Cut E) (q5 : Plot q4) => have q39 := (fun (q7 : Probe)
                                                                    (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Cut E) (q10 : Plot q9) => have q21 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                    (q13 : NSA.Obj.El q11.obj → NSA.Obj.El E.Ω) (q14 : Plot q13) => have q15 := (Plot.app (@Sub.legal_sup G κ C q11) (Plot.app (@legal_V G κ C E q11) q14) :);
                                                                    have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
                                                                    have q18 := (Plot.app (@legal_val G κ C E q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app (@legal_val G κ C E q11) (Plot.app
                                                                    (Plot.asLegal q10 q11) q16) :); (Plot.app (Plot.app q15 (Plot.app q18 q14)) (Plot.app q19 q14) :) :); have q22 := (@plot_fun q7 (fun i => NSA.Obj.El E.Ω) (fun i x =>
                                                                    Obj.Sub (E.V x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => (q4
                                                                    (ieval q8 i)).val w ⊔ (q9 i).val w) q21 :); have q37 := (fun (q23 : NSA.Obj.El q7.obj) => fun (q24 : Probe) => have q34 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                    (Arr q25.obj q24.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El E.Ω) (q28 : Plot q27) => have q29 := (Plot.app (@Sub.legal_sup G κ C q25) (Plot.app
                                                                    (@legal_V G κ C E q25) q28) :); have q30 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q8 q23)) q25 :); have q31 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q30) q28 :); have q32 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q9 q23) q25 :); have q33 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q32) q28 :); (Plot.app (Plot.app q29 q31) q33 :) :); (@plot_fun q24 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x))
                                                                    (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => (q4
                                                                    (ieval q8 q23)).val w ⊔ (q9 q23).val w) q34 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q7) q22) q37 (@plot_proof q7 _ q37) :) :); (@plot_fun q2
                                                                    (fun i => Cut E) (fun i x => Cut E) q6 q6 (fun i => instLawHomInternalSpaceDynZoneSpace) (fun i x => instLawHomInternalSpaceDynZoneSpace) (fun i x2 => q4 i ⊔ x2) q39 :) :);
                                                                    (@plot_fun q1 (fun i => Cut E) (fun i x => Cut E → Cut E) q6 (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i x1 x2 =>
                                                                       x1 ⊔ x2) q41 :))
theorem legal_inf : Legal (· ⊓ · : E.Cut → _ → _) := by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := Space.hom (internalSpace Dyn) C.zoneSpace
                                                                  exact fun (q1 : Probe) => have q41 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Cut E) (q5 : Plot q4) => have q39 := (fun (q7 : Probe)
                                                                    (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Cut E) (q10 : Plot q9) => have q21 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                    (q13 : NSA.Obj.El q11.obj → NSA.Obj.El E.Ω) (q14 : Plot q13) => have q15 := (Plot.app (@Sub.legal_inf G κ C q11) (Plot.app (@legal_V G κ C E q11) q14) :);
                                                                    have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
                                                                    have q18 := (Plot.app (@legal_val G κ C E q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app (@legal_val G κ C E q11) (Plot.app
                                                                    (Plot.asLegal q10 q11) q16) :); (Plot.app (Plot.app q15 (Plot.app q18 q14)) (Plot.app q19 q14) :) :); have q22 := (@plot_fun q7 (fun i => NSA.Obj.El E.Ω) (fun i x =>
                                                                    Obj.Sub (E.V x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => (q4
                                                                    (ieval q8 i)).val w ⊓ (q9 i).val w) q21 :); have q37 := (fun (q23 : NSA.Obj.El q7.obj) => fun (q24 : Probe) => have q34 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                    (Arr q25.obj q24.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El E.Ω) (q28 : Plot q27) => have q29 := (Plot.app (@Sub.legal_inf G κ C q25) (Plot.app
                                                                    (@legal_V G κ C E q25) q28) :); have q30 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q8 q23)) q25 :); have q31 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q30) q28 :); have q32 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q9 q23) q25 :); have q33 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q32) q28 :); (Plot.app (Plot.app q29 q31) q33 :) :); (@plot_fun q24 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x))
                                                                    (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => (q4
                                                                    (ieval q8 q23)).val w ⊓ (q9 q23).val w) q34 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q7) q22) q37 (@plot_proof q7 _ q37) :) :); (@plot_fun q2
                                                                    (fun i => Cut E) (fun i x => Cut E) q6 q6 (fun i => instLawHomInternalSpaceDynZoneSpace) (fun i x => instLawHomInternalSpaceDynZoneSpace) (fun i x2 => q4 i ⊓ x2) q39 :) :);
                                                                    (@plot_fun q1 (fun i => Cut E) (fun i x => Cut E → Cut E) q6 (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i x1 x2 =>
                                                                       x1 ⊓ x2) q41 :))

end Cut

/-- Random flag. -/
@[ext] structure Ray (E : Lab C) where
  val : ∀ w, (E.V w).Flag
  legal : Legal val

namespace Ray

instance : CoeFun E.Ray (fun _ => ∀ w, (E.V w).Flag) := ⟨val⟩
instance : Law E.Ray ((internalSpace Dyn.{0}).hom (Flag.space C)) := Law.pull val
instance : AllLegal E.Ray := ⟨fun x => x.legal⟩

theorem legal_mk : Legal (mk (E := E)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (w : NSA.Obj.El E.Ω) → Obj.Flag (E.V w)), Plot (α := fun i => (w : NSA.Obj.El E.Ω) → Obj.Flag (E.V w)) (S := Space.hom (internalSpace Dyn)
    (Flag.space C)) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Legal (x i)), Plot (α := fun i => Legal (x i)) (S := trivialSpace Unit) x_1 → Plot (α := fun i => Ray E) (S := Space.hom (internalSpace Dyn) (Flag.space C)) fun i =>
    { val := x i, legal := x_1 i } from fun I => plot_fun (α := fun i => (w : NSA.Obj.El E.Ω) → Obj.Flag (E.V w)) (β := fun i x => Legal x → Ray E) fun J r x a => plot_fun (α := fun i => Legal (x i)) (β := fun i x => Ray E)
    fun J_1 r x_1 a_1 => h J_1 (fun j => x (ieval r j)) (Plot.reindex (α := fun i => (w : NSA.Obj.El E.Ω) → Obj.Flag (E.V w)) a r) x_1 a_1
  refine fun I x hx l _hl => (?_ : Plot (α := fun i => Ray E) (S := Space.hom (internalSpace Dyn) (Flag.space C)) fun i => { val := x i, legal := l i }); exact hx
theorem legal_val : Legal (val (E := E)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Ray E), Plot x → Plot fun i => (x i).val from fun I => plot_fun fun J r x a => h J x a
  refine fun I x hx => (?_ : Plot fun i => (x i).val); exact hx

theorem eval_mk (x l) (w) : mk (E := E) x l w = x w := rfl

theorem injective : Function.Injective (val (E := E)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : Min E.Ray := ⟨fun x y => ⟨fun w => x w ⊓ y w, by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Flag.legal_inf J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a))
                                                              (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance : Max E.Ray := ⟨fun x y => ⟨fun w => x w ⊔ y w, by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Flag.legal_sup J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a))
                                                              (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance : LE E.Ray := ⟨fun x y => x.val ≤ y.val⟩
instance : LT E.Ray := ⟨fun x y => x.val < y.val⟩
instance : Lattice E.Ray := injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def (x y : E.Ray) : x ≤ y ↔ ∀ w, x w ≤ y w := .rfl

@[simp] theorem sup_val (x y : E.Ray) (w) : (x ⊔ y) w = x w ⊔ y w := rfl
@[simp] theorem inf_val (x y : E.Ray) (w) : (x ⊓ y) w = x w ⊓ y w := rfl

theorem legal_sup : Legal (· ⊔ · : E.Ray → _ → _) := by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := Space.hom (internalSpace Dyn) (Flag.space C)
                                                                  exact fun (q1 : Probe) => have q41 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q39 := (fun (q7 : Probe)
                                                                    (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Ray E) (q10 : Plot q9) => have q21 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                    (q13 : NSA.Obj.El q11.obj → NSA.Obj.El E.Ω) (q14 : Plot q13) => have q15 := (Plot.app (@Flag.legal_sup G κ C q11) (Plot.app (@legal_V G κ C E q11) q14) :);
                                                                    have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
                                                                    have q18 := (Plot.app (@legal_val G κ C E q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app (@legal_val G κ C E q11) (Plot.app
                                                                    (Plot.asLegal q10 q11) q16) :); (Plot.app (Plot.app q15 (Plot.app q18 q14)) (Plot.app q19 q14) :) :); have q22 := (@plot_fun q7 (fun i => NSA.Obj.El E.Ω) (fun i x =>
                                                                    Obj.Flag (E.V x)) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => (q4
                                                                    (ieval q8 i)).val w ⊔ (q9 i).val w) q21 :); have q37 := (fun (q23 : NSA.Obj.El q7.obj) => fun (q24 : Probe) => have q34 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                    (Arr q25.obj q24.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El E.Ω) (q28 : Plot q27) => have q29 := (Plot.app (@Flag.legal_sup G κ C q25) (Plot.app
                                                                    (@legal_V G κ C E q25) q28) :); have q30 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q8 q23)) q25 :); have q31 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q30) q28 :); have q32 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q9 q23) q25 :); have q33 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q32) q28 :); (Plot.app (Plot.app q29 q31) q33 :) :); (@plot_fun q24 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) (internalSpace Dyn)
                                                                    (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => (q4 (ieval q8 q23)).val w ⊔ (q9 q23).val w) q34 :) :);
                                                                    (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q7) q22) q37 (@plot_proof q7 _ q37) :) :); (@plot_fun q2 (fun i => Ray E) (fun i x => Ray E) q6 q6 (fun i =>
                                                                    instLawHomInternalSpaceDynSpace) (fun i x => instLawHomInternalSpaceDynSpace) (fun i x2 => q4 i ⊔ x2) q39 :) :);
                                                                    (@plot_fun q1 (fun i => Ray E) (fun i x => Ray E → Ray E) q6 (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDynSpace) (fun i x => instLawForallHom) (fun i x1 x2 =>
                                                                       x1 ⊔ x2) q41 :))
theorem legal_inf : Legal (· ⊓ · : E.Ray → _ → _) := by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := Space.hom (internalSpace Dyn) (Flag.space C)
                                                                  exact fun (q1 : Probe) => have q41 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q39 := (fun (q7 : Probe)
                                                                    (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Ray E) (q10 : Plot q9) => have q21 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                    (q13 : NSA.Obj.El q11.obj → NSA.Obj.El E.Ω) (q14 : Plot q13) => have q15 := (Plot.app (@Flag.legal_inf G κ C q11) (Plot.app (@legal_V G κ C E q11) q14) :);
                                                                    have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
                                                                    have q18 := (Plot.app (@legal_val G κ C E q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app (@legal_val G κ C E q11) (Plot.app
                                                                    (Plot.asLegal q10 q11) q16) :); (Plot.app (Plot.app q15 (Plot.app q18 q14)) (Plot.app q19 q14) :) :); have q22 := (@plot_fun q7 (fun i => NSA.Obj.El E.Ω) (fun i x =>
                                                                    Obj.Flag (E.V x)) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => (q4
                                                                    (ieval q8 i)).val w ⊓ (q9 i).val w) q21 :); have q37 := (fun (q23 : NSA.Obj.El q7.obj) => fun (q24 : Probe) => have q34 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                    (Arr q25.obj q24.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El E.Ω) (q28 : Plot q27) => have q29 := (Plot.app (@Flag.legal_inf G κ C q25) (Plot.app
                                                                    (@legal_V G κ C E q25) q28) :); have q30 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q8 q23)) q25 :); have q31 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q30) q28 :); have q32 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q9 q23) q25 :); have q33 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q32) q28 :); (Plot.app (Plot.app q29 q31) q33 :) :); (@plot_fun q24 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) (internalSpace Dyn)
                                                                    (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => (q4 (ieval q8 q23)).val w ⊓ (q9 q23).val w) q34 :) :);
                                                                    (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q7) q22) q37 (@plot_proof q7 _ q37) :) :); (@plot_fun q2 (fun i => Ray E) (fun i x => Ray E) q6 q6 (fun i =>
                                                                    instLawHomInternalSpaceDynSpace) (fun i x => instLawHomInternalSpaceDynSpace) (fun i x2 => q4 i ⊓ x2) q39 :) :);
                                                                    (@plot_fun q1 (fun i => Ray E) (fun i x => Ray E → Ray E) q6 (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDynSpace) (fun i x => instLawForallHom) (fun i x1 x2 =>
                                                                       x1 ⊓ x2) q41 :))

end Ray

namespace Cut

instance : BoundedOrder E.Cut where
  bot := ⟨fun _ => ⊥, by exact fun I => plot_fun fun J r x a => Plot.app (Sub.legal_bot J) (Plot.app (E.legal_V J) a)⟩
  top := ⟨fun _ => ⊤, by exact fun I => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (E.legal_V J) a)⟩
  bot_le _ _ := bot_le
  le_top _ _ := le_top

@[simp] theorem bot_val (w) : (⊥ : E.Cut) w = ⊥ := rfl
@[simp] theorem top_val (w) : (⊤ : E.Cut) w = ⊤ := rfl

instance : IsModularLattice E.Cut where
  sup_inf_le_assoc_of_le := by intros x y z h w; exact sup_inf_le_assoc_of_le _ (h w)

def bit (x : E.Cut) : E.Ray := ⟨fun w => (x w).flag, by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sub.legal_flag J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)⟩
theorem legal_bit : Legal (bit (E := E)) := by unfold bit; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := internalSpace Dyn
                                                                     have q43 := fun (q32 : Cut E) (q33 : Probe) => have q41 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q33.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El E.Ω)
                                                                       (q37 : Plot q36) => have q38 := (Plot.app (@Sub.legal_flag G κ C q34) (Plot.app (@legal_V G κ C E q34) q37) :); have q39 := (@legal_auto _ _ _
                                                                       (@instAllLegal G κ C E) q32 q34 :); have q40 := (Plot.app (Plot.app (@legal_val G κ C E q34) q39) q37 :); (Plot.app q38 q40 :) :);
                                                                       (@plot_fun q33 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace)
                                                                          (fun i w => Sub.flag (q32.val w)) q41 :)
                                                                     exact fun (q1 : Probe) => have q31 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Cut E) (q5 : Plot q4) => have q14 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El E.Ω) (q10 : Plot q9) => have q11 := (Plot.app (@Sub.legal_flag G κ C q7)
                                                                       (Plot.app (@legal_V G κ C E q7) q10) :); have q12 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q13 := (Plot.app (@legal_val G κ C E q7)
                                                                       (Plot.app (Plot.asLegal q5 q7) q12) :); (Plot.app q11 (Plot.app q13 q10) :) :); have q15 := (@plot_fun q2 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6
                                                                       (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => Sub.flag ((q4 i).val w)) q14 :); have q28 := (fun
                                                                       (q16 : NSA.Obj.El q2.obj) => fun (q17 : Probe) => have q25 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q17.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El E.Ω)
                                                                       (q21 : Plot q20) => have q22 := (Plot.app (@Sub.legal_flag G κ C q18) (Plot.app (@legal_V G κ C E q18) q21) :); have q23 := (@legal_auto _ _ _ (@instAllLegal G κ C E)
                                                                       (q4 q16) q18 :); have q24 := (Plot.app (Plot.app (@legal_val G κ C E q18) q23) q21 :); (Plot.app q22 q24 :) :); (@plot_fun q17 (fun i => NSA.Obj.El E.Ω) (fun i x =>
                                                                       Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => Sub.flag ((q4 q16).val w)) q25 :) :);
                                                                       have q29 := (@plot_proof _ (fun i => Legal fun w => Sub.flag ((q4 i).val w)) q28 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_mk G κ C E q2) q15) q28 q29 :) :);
                                                                       (@plot_fun q1 (fun i => Cut E) (fun i x => Ray E) (Space.hom q6 C.zoneSpace) (Space.hom q6 (Flag.space C)) (fun i => instLawHomInternalSpaceDynZoneSpace) (fun i x =>
                                                                          Ray.instLawHomInternalSpaceDynSpace) (fun i x => { val := fun w => Sub.flag (x.val w), legal := q43 x }) q31 :))
theorem bit_val (x : E.Cut) (w) : x.bit w = (x w).flag := rfl

end Cut

/-- For monotone rescoring (`bend`). -/
structure Curve (G : Scale) where
  run : ℝˢ → ℝˢ
  mono : Monotone run
  mod : ∀ ⦃x⦄, G.Mod x → G.Mod (run x)
  legal : Legal run

namespace Curve

instance : CoeFun (Curve G) (fun _ => ℝˢ → ℝˢ) := ⟨run⟩
instance : Law (Curve G) ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) := Law.pull run
instance : AllLegal (Curve G) := ⟨fun f => f.legal⟩
theorem legal_run : Legal (@run G) := by (suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Curve G), Plot x → Plot fun i => (x i).run from fun I => plot_fun fun J r x a => h J x a; refine fun I x hx => (?_ : Plot fun i => (x i).run));
                                           exact hx
set_option maxRecDepth 100000 in
theorem legal_mk : Legal (@mk G) := by
  (suffices q0 : ∀ (I : Probe) (x : NSA.Obj.El I.obj → NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ)), Plot (α := fun (i : NSA.Obj.El I.obj) => NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ)) (S := Space.hom (internalSpace Dyn)
     (internalSpace Dyn)) x → ∀ (m : ∀ (i : NSA.Obj.El I.obj), Monotone (x i)), Plot (α := fun (i : NSA.Obj.El I.obj) => Monotone (x i)) (S := trivialSpace Unit) m → ∀ (n : ∀ (i : NSA.Obj.El I.obj) ⦃x_1 : NSA.Obj.El
     (fixed ℝ)⦄, Scale.Mod G x_1 → Scale.Mod G (x i x_1)), Plot (α := fun (i : NSA.Obj.El I.obj) => ∀ ⦃x_1 : NSA.Obj.El (fixed ℝ)⦄, Scale.Mod G x_1 → Scale.Mod G (x i x_1)) (S := trivialSpace Unit) n → ∀ (l : ∀ (i : NSA.Obj.El I.obj), Legal
     (x i)), Plot (α := fun (i : NSA.Obj.El I.obj) => Legal (x i)) (S := trivialSpace Unit) l → Plot (α := fun (i : NSA.Obj.El I.obj) => Curve G) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn)) fun (i : NSA.Obj.El I.obj) =>
     { run := x i, mono := m i, mod := n i, legal := l i } from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := fixed ℝ
      let q7 := Space.hom (internalSpace Dyn) (internalSpace Dyn)
      let q12 := trivialSpace Unit
      let q33 := Space.hom q12 q7
      let q36 := Space.hom q12 q33
      exact fun (q1 : Probe) => have q38 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5 → NSA.Obj.El q5) (q6 : Plot q4) => have q35 := (fun (q8 : Probe) (q9 : NSA.Obj.El
        (Arr q8.obj q2.obj)) (q10 : ∀ (j : NSA.Obj.El q8.obj), Monotone (q4 (ieval q9 j))) (q11 : Plot q10) => have q32 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q8.obj))
        (q15 : ∀ (j : NSA.Obj.El q13.obj) ⦃x : NSA.Obj.El q5⦄, Scale.Mod G x → Scale.Mod G (q4 (ieval q9 (ieval q14 j)) x)) (q16 : Plot q15) => have q21 := (@Plot.reindex _ _ _ _ _ (@Plot.reindex _ _ _ _ _ q6 q8 q9) q13 q14 :);
        have q25 := (fun (q24 : NSA.Obj.El q13.obj) => q10 (ieval q14 q24) :); have q30 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q13.obj)) (q19 : ∀ (j : NSA.Obj.El q17.obj), Legal (q4 (ieval q9 (ieval q14 (ieval q18 j)))))
        (q20 : Plot q19) => have q23 := (fun (q22 : NSA.Obj.El q17.obj) => q10 (ieval q14 (ieval q18 q22)) :); have q26 := (@Plot.reindex _ _ _ _ q25 (@Plot.reindex _ _ _ _ q10 q11 q13 q14) q17 q18 :); have q28 := (fun
        (q27 : NSA.Obj.El q17.obj) => q15 (ieval q18 q27) :); (q0 _ _ (@Plot.reindex _ _ _ _ _ q21 q17 q18) q23 q26 q28 (@Plot.reindex q13 _ q12 _ q15 q16 q17 q18) q19 q20 :) :); (@plot_fun q13 (fun i => Legal (q4 (ieval q9 (ieval q14 i))))
        (fun i x => Curve G) q12 q7 (fun i => instLawTrivialSpaceUnit (Legal (q4 (ieval q9 (ieval q14 i))))) (fun i x => instLawHomInternalSpaceDyn) (fun j => mk (q4 (ieval q9 (ieval q14 j))) (q10 (ieval q14 j)) (q15 j)) q30 :) :);
        (@plot_fun q8 (fun i => ∀ ⦃x : NSA.Obj.El q5⦄, Scale.Mod G x → Scale.Mod G (q4 (ieval q9 i) x)) (fun i x => Legal (q4 (ieval q9 i)) → Curve G) q12 q33 (fun i => instLawTrivialSpaceUnit
        (∀ ⦃x : NSA.Obj.El q5⦄, Scale.Mod G x → Scale.Mod G (q4 (ieval q9 i) x))) (fun i x => instLawForallHom) (fun j => mk (q4 (ieval q9 j)) (q10 j)) q32 :) :); (@plot_fun q2 (fun i => Monotone (q4 i)) (fun i x =>
        (∀ ⦃x : NSA.Obj.El q5⦄, Scale.Mod G x → Scale.Mod G (q4 i x)) → Legal (q4 i) → Curve G) q12 q36 (fun i => instLawTrivialSpaceUnit (Monotone (q4 i))) (fun i x => instLawForallHom) (fun j => mk (q4 j)) q35 :) :);
        (@plot_fun q1 (fun i => NSA.Obj.El q5 → NSA.Obj.El q5) (fun i x => Monotone x → (∀ ⦃x_1 : NSA.Obj.El q5⦄, Scale.Mod G x_1 → Scale.Mod G (x x_1)) → Legal x → Curve G) q7 (Space.hom q12 q36) (fun i => instLawForallHom) (fun i x =>
           instLawForallHom) (fun x => mk) q38 :)); intro I x hx m _m n _n l _l); exact hx
end Curve

def const (E : Lab C) (a : ℝˢ) (m : G.Mod a) : E.Ray := ⟨fun w => (E.V w).const a m, by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_const J) (Plot.app (E.legal_V J) a_1)) (legal_auto a J)) (plot_proof
  fun i => m)⟩
theorem legal_const : Legal (@const G κ C E) := by unfold const; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q5 := fixed ℝ
                                                                           let q7 := internalSpace Dyn
                                                                           have q56 := fun (q42 : NSA.Obj.El q5) (q43 : Scale.Mod G q42) (q44 : Probe) => have q54 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q44.obj))
                                                                             (q47 : NSA.Obj.El q45.obj → NSA.Obj.El E.Ω) (q48 : Plot q47) => have q49 := (Plot.app (@Obj.legal_const G κ C q45) (Plot.app (@legal_V G κ C E q45) q48) :);
                                                                             have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q42 q45 :); have q52 := (plot_proof (fun (q51 : NSA.Obj.El q45.obj) => q43) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                             (Plot.app q49 q50) (fun (q51 : NSA.Obj.El q45.obj) => q43) q52 :) :);
                                                                             (@plot_fun q44 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace)
                                                                                (fun i w => Obj.const (E.V w) q42 q43) q54 :)
                                                                           exact fun (q1 : Probe) => have q58 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) =>
                                                                             have q41 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : ∀ (j : NSA.Obj.El q8.obj), Scale.Mod G (q4 (ieval q9 j))) (q11 : Plot q10) =>
                                                                             have q23 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El E.Ω) (q15 : Plot q14) => have q16 := (Plot.app
                                                                             (@Obj.legal_const G κ C q12) (Plot.app (@legal_V G κ C E q12) q15) :); have q17 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q12) (plot_id q12) :);
                                                                             have q18 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q12) q17 :); have q19 := (Plot.app q16 (Plot.app (Plot.asLegal q6 q12) q18) :); have q21 := (fun
                                                                             (q20 : NSA.Obj.El q12.obj) => q10 (ieval q13 q20) :); (@Plot.app _ _ _ _ _ _ _ _ q19 q21 (@plot_proof q12 _ q21) :) :); have q24 := (@plot_fun q8 (fun i =>
                                                                             NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => Obj.const
                                                                             (E.V w) (q4 (ieval q9 i)) (q10 i)) q23 :); have q39 := (fun (q25 : NSA.Obj.El q8.obj) => have q36 := (q10 q25 :); (fun (q26 : Probe) => have q35 := (fun
                                                                             (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El E.Ω) (q30 : Plot q29) => have q31 := (Plot.app
                                                                             (@Obj.legal_const G κ C q27) (Plot.app (@legal_V G κ C E q27) q30) :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (q4 (ieval q9 q25)) q27 :);
                                                                             (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q31 q32) (fun (q33 : NSA.Obj.El q27.obj) => q10 q25) (@plot_proof q27 _ (fun (q33 : NSA.Obj.El q27.obj) => q10 q25)) :) :);
                                                                             (@plot_fun q26 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace)
                                                                             (fun i w => Obj.const (E.V w) (q4 (ieval q9 q25)) q36) q35 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_mk G κ C E q8) q24) q39
                                                                             (@plot_proof q8 _ q39) :) :); (@plot_fun q2 (fun i => Scale.Mod G (q4 i)) (fun i x => Ray E) (trivialSpace Unit) (Space.hom q7 (Flag.space C)) (fun i =>
                                                                             instLawTrivialSpaceUnit (Scale.Mod G (q4 i))) (fun i x => Ray.instLawHomInternalSpaceDynSpace) (fun i m =>
                                                                             { val := fun w => Obj.const (E.V w) (q4 i) m, legal := q56 (q4 i) m }) q41 :) :);
                                                                             (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Scale.Mod G x → Ray E) q7 (Space.hom (trivialSpace Unit) (Space.hom q7 (Flag.space C))) (fun i =>
                                                                                instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i a m => { val := fun w => Obj.const (E.V w) a m, legal := q56 a m }) q58 :))
theorem const_val (E : Lab C) (a : ℝˢ) (m : G.Mod a) (w) : const E a m w = (E.V w).const a m := rfl

namespace Ray

instance : Zero E.Ray := ⟨⟨fun _ => 0, by exact fun I => plot_fun fun J r x a => Plot.app (Flag.legal_zero J) (Plot.app (E.legal_V J) a)⟩⟩
instance : Add E.Ray := ⟨fun X Y => ⟨fun w => X w + Y w, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app
  (Plot.app (legal_val J) (legal_auto Y J)) a)⟩⟩
theorem legal_add : Legal (· + · : E.Ray → _ → _) := by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := Space.hom (internalSpace Dyn) (Flag.space C)
                                                                  exact fun (q1 : Probe) => have q41 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q39 := (fun (q7 : Probe)
                                                                    (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Ray E) (q10 : Plot q9) => have q21 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj))
                                                                    (q13 : NSA.Obj.El q11.obj → NSA.Obj.El E.Ω) (q14 : Plot q13) => have q15 := (Plot.app (@Flag.legal_add G κ C q11) (Plot.app (@legal_V G κ C E q11) q14) :);
                                                                    have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
                                                                    have q18 := (Plot.app (@legal_val G κ C E q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app (@legal_val G κ C E q11) (Plot.app
                                                                    (Plot.asLegal q10 q11) q16) :); (Plot.app (Plot.app q15 (Plot.app q18 q14)) (Plot.app q19 q14) :) :); have q22 := (@plot_fun q7 (fun i => NSA.Obj.El E.Ω) (fun i x =>
                                                                    Obj.Flag (E.V x)) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => (q4
                                                                    (ieval q8 i)).val w + (q9 i).val w) q21 :); have q37 := (fun (q23 : NSA.Obj.El q7.obj) => fun (q24 : Probe) => have q34 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                    (Arr q25.obj q24.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El E.Ω) (q28 : Plot q27) => have q29 := (Plot.app (@Flag.legal_add G κ C q25) (Plot.app
                                                                    (@legal_V G κ C E q25) q28) :); have q30 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q8 q23)) q25 :); have q31 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q30) q28 :); have q32 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q9 q23) q25 :); have q33 := (Plot.app (Plot.app
                                                                    (@legal_val G κ C E q25) q32) q28 :); (Plot.app (Plot.app q29 q31) q33 :) :); (@plot_fun q24 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) (internalSpace Dyn)
                                                                    (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => (q4 (ieval q8 q23)).val w + (q9 q23).val w) q34 :) :);
                                                                    (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q7) q22) q37 (@plot_proof q7 _ q37) :) :); (@plot_fun q2 (fun i => Ray E) (fun i x => Ray E) q6 q6 (fun i =>
                                                                    instLawHomInternalSpaceDynSpace) (fun i x => instLawHomInternalSpaceDynSpace) (fun i x2 => q4 i + x2) q39 :) :);
                                                                    (@plot_fun q1 (fun i => Ray E) (fun i x => Ray E → Ray E) q6 (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDynSpace) (fun i x => instLawForallHom) (fun i x1 x2 =>
                                                                       x1 + x2) q41 :))
theorem zero_val (w) : (0 : E.Ray) w = 0 := rfl
theorem add_val (X Y : E.Ray) (w) : (X + Y) w = X w + Y w := rfl

def cut (X : E.Ray) (t : ℝˢ) : E.Cut := ⟨fun w => (X w).cut t, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a))
                                                                    (legal_auto t J)⟩
set_option maxRecDepth 100000 in
theorem legal_cut : Legal (@cut G κ C E) := by unfold cut; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := internalSpace Dyn
                                                                     let q10 := fixed ℝ
                                                                     have q52 := fun (q39 : Ray E) (q40 : NSA.Obj.El q10) (q41 : Probe) => have q50 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q41.obj))
                                                                       (q44 : NSA.Obj.El q42.obj → NSA.Obj.El E.Ω) (q45 : Plot q44) => have q46 := (Plot.app (@Flag.legal_cut G κ C q42) (Plot.app (@legal_V G κ C E q42) q45) :);
                                                                       have q47 := (@legal_auto _ _ _ (@instAllLegal G κ C E) q39 q42 :); have q48 := (Plot.app (Plot.app (@legal_val G κ C E q42) q47) q45 :); have q49 := (@legal_auto _ _ _
                                                                       (NSA.instAllLegalEl q10) q40 q42 :); (Plot.app (Plot.app q46 q48) q49 :) :);
                                                                       (@plot_fun q41 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x)) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace)
                                                                          (fun i w => (q39.val w).cut q40) q50 :)
                                                                     exact fun (q1 : Probe) => have q54 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q38 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q21 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                       (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El E.Ω) (q15 : Plot q14) => have q16 := (Plot.app (@Flag.legal_cut G κ C q12) (Plot.app
                                                                       (@legal_V G κ C E q12) q15) :); have q17 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q12) (plot_id q12) :); have q18 := (Plot.app
                                                                       (@legal_ieval_const q7.obj q2.obj q8 q12) q17 :); have q19 := (Plot.app (@legal_val G κ C E q12) (Plot.app (Plot.asLegal q5 q12) q18) :); (Plot.app (Plot.app q16
                                                                       (Plot.app q19 q15)) (Plot.app (Plot.asLegal q11 q12) q17) :) :); have q22 := (@plot_fun q7 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x)) q6 C.zoneSpace
                                                                       (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => ((q4 (ieval q8 i)).val w).cut (q9 i)) q21 :); have q36 := (fun
                                                                       (q23 : NSA.Obj.El q7.obj) => fun (q24 : Probe) => have q33 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q24.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El E.Ω)
                                                                       (q28 : Plot q27) => have q29 := (Plot.app (@Flag.legal_cut G κ C q25) (Plot.app (@legal_V G κ C E q25) q28) :); have q30 := (@legal_auto _ _ _ (@instAllLegal G κ C E)
                                                                       (q4 (ieval q8 q23)) q25 :); have q31 := (Plot.app (Plot.app (@legal_val G κ C E q25) q30) q28 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10)
                                                                       (q9 q23) q25 :); (Plot.app (Plot.app q29 q31) q32 :) :); (@plot_fun q24 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Sub (E.V x)) q6 C.zoneSpace (fun i =>
                                                                       instLawElInternalSpaceDyn E.Ω) (fun i x => Sub.instLawZoneSpace) (fun i w => ((q4 (ieval q8 q23)).val w).cut (q9 q23)) q33 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                       (@Cut.legal_mk G κ C E q7) q22) q36 (@plot_proof q7 _ q36) :) :); (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => Cut E) q6 (Space.hom q6 C.zoneSpace) (fun i =>
                                                                       instLawElInternalSpaceDyn q10) (fun i x => Cut.instLawHomInternalSpaceDynZoneSpace) (fun i t =>
                                                                       { val := fun w => ((q4 i).val w).cut t, legal := q52 (q4 i) t }) q38 :) :);
                                                                       (@plot_fun q1 (fun i => Ray E) (fun i x => NSA.Obj.El q10 → Cut E) (Space.hom q6 (Flag.space C)) (Space.hom q6 (Space.hom q6 C.zoneSpace)) (fun i =>
                                                                          instLawHomInternalSpaceDynSpace) (fun i x => instLawForallHom) (fun i X t => { val := fun w => (X.val w).cut t, legal := q52 X t }) q54 :))
theorem cut_val (X : E.Ray) (t : ℝˢ) (w) : cut X t w = (X w).cut t := rfl

def bend (X : E.Ray) (f : Curve G) : E.Ray := ⟨fun w => (X w).rescore f f.mono f.mod f.legal, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_rescore J) (Plot.app
                                                                                                   (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Curve.legal_run J) (legal_auto f J))) (plot_proof
                                                                                                   fun i => f.mono)) (plot_proof fun i => f.mod)) (plot_proof fun i => f.legal)⟩
set_option maxRecDepth 100000 in
theorem legal_bend : Legal (@bend G κ C E) := by unfold bend; (set_option backward.isDefEq.respectTransparency false in
                                                                        let q6 := internalSpace Dyn
                                                                        let q7 := Space.hom q6 (Flag.space C)
                                                                        have q31 := @Curve.mono G
                                                                        have q32 := @Curve.mod G
                                                                        have q33 := @Curve.legal G
                                                                        have q90 := fun (q64 : Ray E) (q65 : Curve G) (q66 : Probe) => have q85 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q66.obj))
                                                                          (q69 : NSA.Obj.El q67.obj → NSA.Obj.El E.Ω) (q70 : Plot q69) => have q71 := (Plot.app (@Flag.legal_rescore G κ C q67) (Plot.app (@legal_V G κ C E q67) q70) :);
                                                                          have q72 := (@legal_auto _ _ _ (@instAllLegal G κ C E) q64 q67 :); have q73 := (Plot.app (Plot.app (@legal_val G κ C E q67) q72) q70 :);
                                                                          have q74 := (@legal_auto _ _ _ (@Curve.instAllLegal G) q65 q67 :); have q75 := (Plot.app (Plot.app q71 q73) (Plot.app (@Curve.legal_run G q67) q74) :);
                                                                          have q77 := (fun (q76 : NSA.Obj.El q67.obj) => @Curve.mono G q65 :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ q75 q77 (plot_proof q77) :); have q80 := (fun
                                                                          (q79 : NSA.Obj.El q67.obj) => @Curve.mod G q65 :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q78 q80 (@plot_proof q67 _ q80) :); have q83 := (fun
                                                                          (q82 : NSA.Obj.El q67.obj) => @Curve.legal G q65 :); (@Plot.app _ _ _ _ _ _ _ _ q81 q83 (plot_proof q83) :) :); have q86 := (@Curve.mono G q65 :);
                                                                          have q87 := (@Curve.mod G q65 :); have q88 := (@Curve.legal G q65 :);
                                                                          (@plot_fun q66 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace)
                                                                             (fun i w => Flag.rescore (q64.val w) q65.run q86 q87 q88) q85 :)
                                                                        exact fun (q1 : Probe) => have q92 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q63 := (fun
                                                                          (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → Curve G) (q11 : Plot q10) => have q30 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                          (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El E.Ω) (q15 : Plot q14) => have q16 := (Plot.app (@Flag.legal_rescore G κ C q12) (Plot.app
                                                                          (@legal_V G κ C E q12) q15) :); have q17 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q12) (plot_id q12) :); have q18 := (Plot.app
                                                                          (@legal_ieval_const q8.obj q2.obj q9 q12) q17 :); have q19 := (Plot.app (@legal_val G κ C E q12) (Plot.app (Plot.asLegal q5 q12) q18) :); have q20 := (Plot.app
                                                                          (@Curve.legal_run G q12) (Plot.app (Plot.asLegal q11 q12) q17) :); have q22 := (fun (q21 : NSA.Obj.El q12.obj) => @Curve.mono G (q10 (ieval q13 q21)) :);
                                                                          have q23 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q16 (Plot.app q19 q15)) q20) q22 (plot_proof q22) :); have q25 := (fun (q24 : NSA.Obj.El q12.obj) =>
                                                                          @Curve.mod G (q10 (ieval q13 q24)) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 q25 (@plot_proof q12 _ q25) :); have q28 := (fun (q27 : NSA.Obj.El q12.obj) =>
                                                                          @Curve.legal G (q10 (ieval q13 q27)) :); (@Plot.app _ _ _ _ _ _ _ _ q26 q28 (@plot_proof q12 _ q28) :) :); have q34 := (@plot_fun q8 (fun i => NSA.Obj.El E.Ω)
                                                                          (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => Flag.rescore ((q4
                                                                          (ieval q9 i)).val w) (q10 i).run (q31 (q10 i)) (q32 (q10 i)) (q33 (q10 i))) q30 :); have q61 := (fun (q35 : NSA.Obj.El q8.obj) => have q56 := (@Curve.mono G
                                                                          (q10 q35) :); have q57 := (@Curve.mod G (q10 q35) :); have q58 := (@Curve.legal G (q10 q35) :); (fun (q36 : Probe) => have q55 := (fun (q37 : Probe) (q38 : NSA.Obj.El
                                                                          (Arr q37.obj q36.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El E.Ω) (q40 : Plot q39) => have q41 := (Plot.app (@Flag.legal_rescore G κ C q37) (Plot.app
                                                                          (@legal_V G κ C E q37) q40) :); have q42 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q9 q35)) q37 :); have q43 := (Plot.app (Plot.app
                                                                          (@legal_val G κ C E q37) q42) q40 :); have q44 := (@legal_auto _ _ _ (@Curve.instAllLegal G) (q10 q35) q37 :); have q45 := (Plot.app (Plot.app q41 q43) (Plot.app
                                                                          (@Curve.legal_run G q37) q44) :); have q47 := (fun (q46 : NSA.Obj.El q37.obj) => @Curve.mono G (q10 q35) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ q45 q47
                                                                          (plot_proof q47) :); have q50 := (fun (q49 : NSA.Obj.El q37.obj) => @Curve.mod G (q10 q35) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 q50
                                                                          (@plot_proof q37 _ q50) :); have q53 := (fun (q52 : NSA.Obj.El q37.obj) => @Curve.legal G (q10 q35) :); (@Plot.app _ _ _ _ _ _ _ _ q51 q53
                                                                          (@plot_proof q37 _ q53) :) :); (@plot_fun q36 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω)
                                                                          (fun i x => Flag.instLawSpace) (fun i w => Flag.rescore ((q4 (ieval q9 q35)).val w) (q10 q35).run q56 q57 q58) q55 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                          (@legal_mk G κ C E q8) q34) q61 (@plot_proof q8 _ q61) :) :); (@plot_fun q2 (fun i => Curve G) (fun i x => Ray E) (Space.hom q6 q6) q7 (fun i =>
                                                                          Curve.instLawHomInternalSpaceDyn) (fun i x => instLawHomInternalSpaceDynSpace) (fun i f =>
                                                                          { val := fun w => Flag.rescore ((q4 i).val w) f.run (q31 f) (q32 f) (q33 f), legal := q90 (q4 i) f }) q63 :) :);
                                                                          (@plot_fun q1 (fun i => Ray E) (fun i x => Curve G → Ray E) q7 (Space.hom (Space.hom q6 q6) q7) (fun i => instLawHomInternalSpaceDynSpace) (fun i x =>
                                                                             instLawForallHom) (fun i X f => { val := fun w => Flag.rescore (X.val w) f.run (q31 f) (q32 f) (q33 f), legal := q90 X f }) q92 :))
theorem bend_val (X : E.Ray) (f : Curve G) (w) : bend X f w = (X w).rescore f f.mono f.mod f.legal := rfl

/-- Multiply scores by a (clipped to nonnegative). -/
def scale (X : E.Ray) (a : ℝˢ) (m : G.Mod a) : E.Ray := ⟨fun w => (X w).scale a m, by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app
                                                                                        (legal_val J) (legal_auto X J)) a_1)) (legal_auto a J)) (plot_proof fun i => m)⟩
set_option maxRecDepth 100000 in
theorem legal_scale : Legal (@scale G κ C E) := by unfold scale; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q6 := internalSpace Dyn
                                                                           let q7 := Space.hom q6 (Flag.space C)
                                                                           let q11 := fixed ℝ
                                                                           have q68 := fun (q51 : Ray E) (q52 : NSA.Obj.El q11) (q53 : Scale.Mod G q52) (q54 : Probe) => have q66 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q54.obj))
                                                                             (q57 : NSA.Obj.El q55.obj → NSA.Obj.El E.Ω) (q58 : Plot q57) => have q59 := (Plot.app (@Flag.legal_scale G κ C q55) (Plot.app (@legal_V G κ C E q55) q58) :);
                                                                             have q60 := (@legal_auto _ _ _ (@instAllLegal G κ C E) q51 q55 :); have q61 := (Plot.app (Plot.app (@legal_val G κ C E q55) q60) q58 :);
                                                                             have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl q11) q52 q55 :); have q64 := (plot_proof (fun (q63 : NSA.Obj.El q55.obj) => q53) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                             (Plot.app (Plot.app q59 q61) q62) (fun (q63 : NSA.Obj.El q55.obj) => q53) q64 :) :);
                                                                             (@plot_fun q54 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace)
                                                                                (fun i w => Flag.scale (q51.val w) q52 q53) q66 :)
                                                                           let q71 := Space.hom (trivialSpace Unit) q7
                                                                           exact fun (q1 : Probe) => have q73 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q70 := (fun
                                                                             (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El q11) (q12 : Plot q10) => have q50 := (fun (q13 : Probe) (q14 : NSA.Obj.El
                                                                             (Arr q13.obj q8.obj)) (q15 : ∀ (j : NSA.Obj.El q13.obj), Scale.Mod G (q10 (ieval q14 j))) (q16 : Plot q15) => have q30 := (fun (q17 : Probe) (q18 : NSA.Obj.El
                                                                             (Arr q17.obj q13.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El E.Ω) (q20 : Plot q19) => have q21 := (Plot.app (@Flag.legal_scale G κ C q17) (Plot.app
                                                                             (@legal_V G κ C E q17) q20) :); have q22 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q17) (plot_id q17) :); have q23 := (Plot.app
                                                                             (@legal_ieval_const q13.obj q8.obj q14 q17) q22 :); have q24 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q17) q23 :); have q25 := (Plot.app
                                                                             (@legal_val G κ C E q17) (Plot.app (Plot.asLegal q5 q17) q24) :); have q26 := (Plot.app (Plot.app q21 (Plot.app q25 q20)) (Plot.app (Plot.asLegal q12 q17) q23) :);
                                                                             have q28 := (fun (q27 : NSA.Obj.El q17.obj) => q15 (ieval q18 q27) :); (@Plot.app _ _ _ _ _ _ _ _ q26 q28 (@plot_proof q17 _ q28) :) :); have q31 := (@plot_fun q13
                                                                             (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w =>
                                                                             Flag.scale ((q4 (ieval q9 (ieval q14 i))).val w) (q10 (ieval q14 i)) (q15 i)) q30 :); have q48 := (fun (q32 : NSA.Obj.El q13.obj) => have q45 := (q15 q32 :); (fun
                                                                             (q33 : Probe) => have q44 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q33.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El E.Ω) (q37 : Plot q36) =>
                                                                             have q38 := (Plot.app (@Flag.legal_scale G κ C q34) (Plot.app (@legal_V G κ C E q34) q37) :); have q39 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q9
                                                                             (ieval q14 q32))) q34 :); have q40 := (Plot.app (Plot.app (@legal_val G κ C E q34) q39) q37 :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl q11) (q10
                                                                             (ieval q14 q32)) q34 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q38 q40) q41) (fun (q42 : NSA.Obj.El q34.obj) => q15 q32) (@plot_proof q34 _ (fun
                                                                             (q42 : NSA.Obj.El q34.obj) => q15 q32)) :) :); (@plot_fun q33 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i =>
                                                                             instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => Flag.scale ((q4 (ieval q9 (ieval q14 q32))).val w) (q10
                                                                             (ieval q14 q32)) q45) q44 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q13) q31) q48 (@plot_proof q13 _ q48) :) :); (@plot_fun q8 (fun i =>
                                                                             Scale.Mod G (q10 i)) (fun i x => Ray E) (trivialSpace Unit) q7 (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q10 i))) (fun i x =>
                                                                             instLawHomInternalSpaceDynSpace) (fun i m => { val := fun w => Flag.scale ((q4 (ieval q9 i)).val w) (q10 i) m, legal := q68 (q4 (ieval q9 i))
                                                                                                                              (q10 i) m }) q50 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q11) (fun i x => Scale.Mod G x → Ray E) q6 q71
                                                                             (fun i => instLawElInternalSpaceDyn q11) (fun i x => instLawForallHom) (fun i a m =>
                                                                             { val := fun w => Flag.scale ((q4 i).val w) a m, legal := q68 (q4 i) a m }) q70 :) :);
                                                                             (@plot_fun q1 (fun i => Ray E) (fun i x => (a : NSA.Obj.El q11) → Scale.Mod G a → Ray E) q7 (Space.hom q6 q71) (fun i => instLawHomInternalSpaceDynSpace)
                                                                                (fun i x => instLawForallHom) (fun i X a m => { val := fun w => Flag.scale (X.val w) a m, legal := q68 X a m }) q73 :))
theorem scale_val (X : E.Ray) (a : ℝˢ) (m : G.Mod a) (w) : scale X a m w = (X w).scale a m := rfl

def shift (X : E.Ray) (a : ℝˢ) (m : G.Mod a) : E.Ray := ⟨fun w => (X w).shift a m, by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_shift J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app
                                                                                        (legal_val J) (legal_auto X J)) a_1)) (legal_auto a J)) (plot_proof fun i => m)⟩
set_option maxRecDepth 100000 in
theorem legal_shift : Legal (@shift G κ C E) := by unfold shift; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q6 := internalSpace Dyn
                                                                           let q7 := Space.hom q6 (Flag.space C)
                                                                           let q11 := fixed ℝ
                                                                           have q68 := fun (q51 : Ray E) (q52 : NSA.Obj.El q11) (q53 : Scale.Mod G q52) (q54 : Probe) => have q66 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q54.obj))
                                                                             (q57 : NSA.Obj.El q55.obj → NSA.Obj.El E.Ω) (q58 : Plot q57) => have q59 := (Plot.app (@Flag.legal_shift G κ C q55) (Plot.app (@legal_V G κ C E q55) q58) :);
                                                                             have q60 := (@legal_auto _ _ _ (@instAllLegal G κ C E) q51 q55 :); have q61 := (Plot.app (Plot.app (@legal_val G κ C E q55) q60) q58 :);
                                                                             have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl q11) q52 q55 :); have q64 := (plot_proof (fun (q63 : NSA.Obj.El q55.obj) => q53) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                             (Plot.app (Plot.app q59 q61) q62) (fun (q63 : NSA.Obj.El q55.obj) => q53) q64 :) :);
                                                                             (@plot_fun q54 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace)
                                                                                (fun i w => Flag.shift (q51.val w) q52 q53) q66 :)
                                                                           let q71 := Space.hom (trivialSpace Unit) q7
                                                                           exact fun (q1 : Probe) => have q73 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q70 := (fun
                                                                             (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El q11) (q12 : Plot q10) => have q50 := (fun (q13 : Probe) (q14 : NSA.Obj.El
                                                                             (Arr q13.obj q8.obj)) (q15 : ∀ (j : NSA.Obj.El q13.obj), Scale.Mod G (q10 (ieval q14 j))) (q16 : Plot q15) => have q30 := (fun (q17 : Probe) (q18 : NSA.Obj.El
                                                                             (Arr q17.obj q13.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El E.Ω) (q20 : Plot q19) => have q21 := (Plot.app (@Flag.legal_shift G κ C q17) (Plot.app
                                                                             (@legal_V G κ C E q17) q20) :); have q22 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q17) (plot_id q17) :); have q23 := (Plot.app
                                                                             (@legal_ieval_const q13.obj q8.obj q14 q17) q22 :); have q24 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q17) q23 :); have q25 := (Plot.app
                                                                             (@legal_val G κ C E q17) (Plot.app (Plot.asLegal q5 q17) q24) :); have q26 := (Plot.app (Plot.app q21 (Plot.app q25 q20)) (Plot.app (Plot.asLegal q12 q17) q23) :);
                                                                             have q28 := (fun (q27 : NSA.Obj.El q17.obj) => q15 (ieval q18 q27) :); (@Plot.app _ _ _ _ _ _ _ _ q26 q28 (@plot_proof q17 _ q28) :) :); have q31 := (@plot_fun q13
                                                                             (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w =>
                                                                             Flag.shift ((q4 (ieval q9 (ieval q14 i))).val w) (q10 (ieval q14 i)) (q15 i)) q30 :); have q48 := (fun (q32 : NSA.Obj.El q13.obj) => have q45 := (q15 q32 :); (fun
                                                                             (q33 : Probe) => have q44 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q33.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El E.Ω) (q37 : Plot q36) =>
                                                                             have q38 := (Plot.app (@Flag.legal_shift G κ C q34) (Plot.app (@legal_V G κ C E q34) q37) :); have q39 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (q4 (ieval q9
                                                                             (ieval q14 q32))) q34 :); have q40 := (Plot.app (Plot.app (@legal_val G κ C E q34) q39) q37 :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl q11) (q10
                                                                             (ieval q14 q32)) q34 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q38 q40) q41) (fun (q42 : NSA.Obj.El q34.obj) => q15 q32) (@plot_proof q34 _ (fun
                                                                             (q42 : NSA.Obj.El q34.obj) => q15 q32)) :) :); (@plot_fun q33 (fun i => NSA.Obj.El E.Ω) (fun i x => Obj.Flag (E.V x)) q6 (Flag.space C) (fun i =>
                                                                             instLawElInternalSpaceDyn E.Ω) (fun i x => Flag.instLawSpace) (fun i w => Flag.shift ((q4 (ieval q9 (ieval q14 q32))).val w) (q10
                                                                             (ieval q14 q32)) q45) q44 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C E q13) q31) q48 (@plot_proof q13 _ q48) :) :); (@plot_fun q8 (fun i =>
                                                                             Scale.Mod G (q10 i)) (fun i x => Ray E) (trivialSpace Unit) q7 (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q10 i))) (fun i x =>
                                                                             instLawHomInternalSpaceDynSpace) (fun i m => { val := fun w => Flag.shift ((q4 (ieval q9 i)).val w) (q10 i) m, legal := q68 (q4 (ieval q9 i))
                                                                                                                              (q10 i) m }) q50 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q11) (fun i x => Scale.Mod G x → Ray E) q6 q71
                                                                             (fun i => instLawElInternalSpaceDyn q11) (fun i x => instLawForallHom) (fun i a m =>
                                                                             { val := fun w => Flag.shift ((q4 i).val w) a m, legal := q68 (q4 i) a m }) q70 :) :);
                                                                             (@plot_fun q1 (fun i => Ray E) (fun i x => (a : NSA.Obj.El q11) → Scale.Mod G a → Ray E) q7 (Space.hom q6 q71) (fun i => instLawHomInternalSpaceDynSpace)
                                                                                (fun i x => instLawForallHom) (fun i X a m => { val := fun w => Flag.shift (X.val w) a m, legal := q68 X a m }) q73 :))
theorem shift_val (X : E.Ray) (a : ℝˢ) (m : G.Mod a) (w) : shift X a m w = (X w).shift a m := rfl

def d2 (X Y : E.Ray) := E.mean (fun w => (X w).d (Y w) ^ 2)
theorem legal_d2 : Legal (@d2 G κ C E) := by unfold d2; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app
  (Plot.app (Flag.legal_d J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)) (Plot.app
  (Plot.app (legal_val J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)))
theorem stat_d2 (X Y : E.Ray) :
    E.Stat (d2 X Y) (fun w => (X w).d (Y w) ^ 2) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app
    (Plot.app (legal_val J) (legal_auto Y J)) a))) _

def pair (X Y : E.Ray) := E.mean (fun w => (X w).pair (Y w))
theorem legal_pair : Legal (@pair G κ C E) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app
  (Flag.legal_pair J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)) (Plot.app (Plot.app
  (legal_val J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))
theorem stat_pair (X Y : E.Ray) :
    E.Stat (pair X Y) (fun w => (X w).pair (Y w)) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_pair J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J)
    (legal_auto Y J)) a)) _

def over (X Y : E.Ray) := E.mean (fun w => (X w).over (Y w))
theorem legal_over : Legal (@over G κ C E) := by unfold over; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app
  (Flag.legal_over J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)) (Plot.app (Plot.app
  (legal_val J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))
theorem stat_over (X Y : E.Ray) :
    E.Stat (over X Y) (fun w => (X w).over (Y w)) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_over J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J)
    (legal_auto Y J)) a)) _

def tr (X : E.Ray) := E.mean (fun w => (X w).tr)
theorem legal_tr : Legal (@tr G κ C E) := by unfold tr; exact fun I => plot_fun fun J r x a => Plot.app (legal_mean E J) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Flag.legal_tr J_1) (Plot.app (E.legal_V J_1) a_1)) (Plot.app
  (Plot.app (legal_val J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))
theorem stat_tr (X : E.Ray) :
    E.Stat (tr X) (fun w => (X w).tr) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Flag.legal_tr J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) _

/-- Integrated square positive part of x−y+a, using pair law. -/
def tail2 (X Y : E.Ray) (a : G.R) := E.mean (fun w => (X w).tail (Y w) a ^ 2)
theorem legal_tail2 : Legal (@tail2 G κ C E) := by unfold tail2; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (legal_mean E J_2) (plot_fun fun J_3 r_2 x_3 a_3 => Plot.app
  (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_tail J_3) (Plot.app (E.legal_V J_3) a_3)) (Plot.app (Plot.app (legal_val J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3)) (Plot.app (Plot.app (legal_val J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) a_3)) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
theorem stat_tail2 (X Y : E.Ray) (a : G.R) :
    E.Stat (tail2 X Y a) (fun w => (X w).tail (Y w) a ^ 2) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_tail J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app (legal_val J)
    (legal_auto X J)) a_1)) (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a_1)) (legal_auto a J))) _

def energy (X : E.Ray) := X.pair X
theorem legal_energy : Legal (@energy G κ C E) := by unfold energy; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_pair J) a) a
theorem stat_energy (X : E.Ray) :
    E.Stat X.energy (fun w => (X w).pair (X w)) := stat_pair X X
end Ray

namespace Cut

def dim (x : E.Cut) := E.mean (fun w => (x w).dim)
theorem legal_dim : Legal (@dim G κ C E) := by unfold dim; exact fun I => plot_fun fun J r x a => Plot.app (legal_mean E J) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (E.legal_V J_1) a_1)) (Plot.app
  (Plot.app (legal_val J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))
theorem stat_dim (x : E.Cut) :
    E.Stat (dim x) (fun w => (x w).dim) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) _

def leak (x y : E.Cut) := E.mean (fun w => (x w).leak (y w))
theorem legal_leak : Legal (@leak G κ C E) := by unfold leak; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app
  (Sub.legal_leak J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)) (Plot.app (Plot.app
  (legal_val J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2))
theorem stat_leak (x y : E.Cut) :
    E.Stat (leak x y) (fun w => (x w).leak (y w)) :=
  E.stat_mean (l := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_val J)
    (legal_auto y J)) a)) _

end Cut

example (X : E.Ray) : 0 ≤ X.energy := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 0 ≤ Flag.pair (X.val w) (X.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_zero G κ C E) (@Ray.stat_energy G κ C E X) (id q0))); intro w
  (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ x * x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q1 := X.val w
      have q2 := @Stage.Eval.x G κ C (E.V w) q1 q1 (stageOf q1 q1)
      have q3 := Stage.le (@Stage.zero G κ C (E.V w) q1 q1 (stageOf q1 q1)) (Stage.Eval.pair q2 q2)
      exact Stage.finish _ q3 q0)); intro x; intros; exact mul_self_nonneg x

theorem Cut.pilot_eq (x y : E.Cut) :
    E.Goal (x = y) (fun w => x w = y w) := fun h => Cut.ext (funext h)

theorem Cut.pilot_le (x y : E.Cut) :
    E.Goal (x ≤ y) (fun w => x w ≤ y w) := fun h => h

theorem Ray.pilot_eq (x y : E.Ray) :
    E.Goal (x = y) (fun w => x w = y w) := fun h => Ray.ext (funext h)

theorem Ray.pilot_le (x y : E.Ray) :
    E.Goal (x ≤ y) (fun w => x w ≤ y w) := fun h => h

end OAI.NumberTheory.RankCircuits.XTR.Lab
