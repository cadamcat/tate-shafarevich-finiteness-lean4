-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Line

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical

section
variable (I : Type)

def address (n : ℕ) : font.Key := ⟨.unit,0,⟨⟨0,0,n,.inl 0⟩,.inl 0⟩⟩

/-- Assign distinct keys in finite case. -/
def slug : I → font.Key :=
  if h : Finite I then
    letI := h; letI := Fintype.ofFinite I
    fun i => address (Fintype.equivFin I i)
  else fun _ => address 0

lemma slug_inj [Finite I] : Function.Injective (slug I) := by
  let := Fintype.ofFinite I
  intro i j e
  simp [slug,show Finite I from inferInstance,address] at e
  exact (Fintype.equivFin I).injective (Fin.ext e)

/-- Standard construction of generic output using those keys. -/
def plate : font.Expr I :=
  if h : Finite I then
    letI := h; letI := Fintype.ofFinite I
    ⟨fun k i => if slug I i = k then 1 else 0,
     Trunc.mk ⟨Finset.univ.val.map (slug I),by
       intro k
       simp
       apply or_iff_not_imp_left.mpr; intro h
       funext i
       exact if_neg (fun e => h ⟨i,e⟩)⟩⟩
  else 0

end

def lettersAt (I : NSA.Obj.{0}) : I ⟶ᵢ keys letters := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Alphabet.Key font) (fun ρ => slug (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I (keys letters)) (by
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                              (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                                                              (keys letters) _ (fun i => Alphabet.Key font) q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                              (@Transfer.tr_std q1 _ _))) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                              ρ.2 → Alphabet.Key font) (fun ρ => slug ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I (keys letters)) (fun i =>
                                                              ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q8 :)
                                                            exact Transfer.doneClose _ _ q10))

def stamp (I : NSA.Obj.{0}) : Expr (tgt I) := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet.Expr font (delta% ρ.2)) (fun ρ => plate (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) (exprs (tgt I)) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q12 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                     (@Transfer.tr_std q1 Alphabet font) :); have q10 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q4 :); have q7 := (@Transfer.Prog.models_push q1
                                                     ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I) (fun i =>
                                                     ⟨PUnit.unit, font⟩) (fun i => q2 i) q5 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1
                                                     ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet.Expr font ρ.2) (fun ρ => plate ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (exprs
                                                     (tgt I)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q10 :)
                                                   exact Transfer.doneClose _ _ q12))

variable {I : NSA.Obj.{0}}

lemma stamp_dot [hi : HFinite I] (k t j) (i : I) :
    dot ((stamp I).row k t j) i ∈ D.intRing := by
  have e : dot ((stamp I).row k t j) i = 0 ∨ dot ((stamp I).row k t j) i = 1 := by
    (suffices q0 : ∀ {x8 : Type}, ∀ [x9 : Finite x8], ∀ (x10 : font.Tag), ∀ (x11 : ℝ), ∀ (x12 : Alphabet.Store font), ∀ (x13 : x8), @Or (@Eq ℤ (DFunLike.coe (plate x8) { tag := x10, time := x11, store := x12 } x13) (@OfNat.ofNat ℤ
       (nat_lit 0) Zero.toOfNat0)) (@Eq ℤ (DFunLike.coe (plate x8) { tag := x10, time := x11, store := x12 } x13) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := Expr.row (stamp I) k t j
        have q17 := @Expr.row._proof_1 letters (tgt I) (stamp I) k t j
        have q33 := fun (q22 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 Alphabet font) :);
          have q31 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 I q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q23 (@Transfer.Prog.models_empty q22) q24 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q25 :); have q28 := (@Transfer.Prog.models_push q22 ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I) (fun i => ⟨PUnit.unit, font⟩) (fun i => q23 i) q26 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q28 :);
          have q30 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet.Expr font ρ.2) (fun ρ => plate ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (exprs (tgt I))
          (fun i => ⟨PUnit.unit, q23 i⟩) q25 q29 :); (Transfer.doneBase q22 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q31 :)
        have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q59 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q57 := (fun (q7 : ShelfModel.Sample → font.Tag)
          (q8 : Rep q5.stage k q7) => have q55 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q5.stage t q9) => have q53 := (fun (q11 : ShelfModel.Sample → Alphabet.Store font) (q12 : Rep q5.stage j q11) => have q51 := (fun
          (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run i))) (q15 : Rep q13.stage i q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
          (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Alphabet font) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q19 :); have q21 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Alphabet)
          (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I) (fun i => ⟨PUnit.unit, font⟩) (fun i => q2 (q5.run (q13.run i))) q18 q20 :);
          have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q19 :); have q35 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs
          (tgt I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I)) (stamp I) (fun i =>
          ⟨⟨PUnit.unit, font⟩, q2 (q5.run (q13.run i))⟩) (fun i => plate (q2 (q5.run (q13.run i)))) q21 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.Tag) (tags letters) _ k _ (fun i => q7 (q13.run i)) q35
          (Rep.reidx q8 q13) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q9 (q13.run i)) q36 (Rep.reidx q10 q13) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.1.1.1.2)
          (stores letters) _ j _ (fun i => q11 (q13.run i)) q37 (Rep.reidx q12 q13) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ k _ (fun i => q7 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
          (Rep.reidx q8 q13) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q13.run i))) q39 (Rep.reidx (Rep.reidx q3 q5) q13) :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q38 :); have q42 := (@Transfer.Prog.models_push ((q13.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (((fun ρ =>
          font.Coef ρ.1.2 ρ.2) : ((_ : (_ : PUnit.{1}) × font.Tag) × Type → Type)) :) (((coefs k (tgt I)) : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) (tags letters) Transfer.Prog.empty k) I) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × font.Tag) × Type))) :) ((q16 : (Coef k (tgt I))) :) (((fun i => ⟨⟨PUnit.unit, q7
          (q13.run i)⟩, q2 (q5.run (q13.run i))⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × font.Tag) × Type)) :) (((fun i => DFunLike.coe (plate (q2 (q5.run
          (q13.run i)))) { tag := q7 (q13.run i), time := q9 (q13.run i), store := q11 (q13.run i) }) : ((i : ShelfModel.Sample) → font.Coef { tag := q7 (q13.run i), time := q9 (q13.run i), store := q11 (q13.run i) : Alphabet.Key font }.tag
          (q2 (q5.run (q13.run i))))) :) q40 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q14 q42 q15 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@dot._proof_1 k I q16 i) _ q43 :);
          have q45 := (Transfer.tr_eq _ _ (dot q16 i) _ _ _ q44 (@Transfer.tr_std q13.stage ℤ 0) :); have q46 := (Transfer.tr_eq _ _ (dot q16 i) _ _ _ q44 (@Transfer.tr_std q13.stage ℤ 1) :); have q49 := (fun (q47 : ShelfModel.Sample) =>
          @q0 _ (q6 (q13.run q47)) (q7 (q13.run q47)) (q9 (q13.run q47)) (q11 (q13.run q47)) (q14 q47) :); have q50 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q45 q46) q49 :); (Transfer.doneBase q13.stage _ q50 :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q51 :) :); (Transfer.dischargeFixed _ _ (stores letters) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℝ) q55 :) :); (Transfer.dischargeFixed _ _ (tags letters) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q57 :) :); (Transfer.dischargeProof _ _ _ hi _ q4 q59 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
        exact Transfer.doneClose _ _ q62); clear I stamp_dot hi k t j i; intro I hi k t j i)
    rw [plate,dif_pos (inferInstance : Finite I)]
    change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split <;> simp
  rcases e with h|h <;> simp [h]

lemma stamp_entry [hi : HFinite I] (k : Key letters) (i : I) :
    dot ((stamp I).row k.tag k.time k.store) i =
      if lettersAt I i = k then 1 else 0 := by
  (suffices q0 : ∀ {x5 : Type}, ∀ [x6 : Finite x5], ∀ (x7 : Alphabet.Key font), ∀ (x8 : x5), @Eq ℤ (@DFunLike.coe (Alphabet.Expr font x5) (Alphabet.Key font) (fun k => font.Coef k.tag x5) _ (plate x5)
     (@Alphabet.Key.mk font x7.tag x7.time x7.store) x8) (@ite ℤ (slug x5 x8 = x7) _ (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := keys letters
      let q13 := Expr.row (stamp I) (Key.tag k) (Key.time k) (Key.store k)
      have q17 := @Expr.row._proof_1 letters (tgt I) (stamp I) (Key.tag k) (Key.time k) (Key.store k)
      have q33 := fun (q22 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q22) (@Transfer.tr_std q22 Alphabet font) :);
        have q31 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 I q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q23 (@Transfer.Prog.models_empty q22) q24 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q25 :); have q28 := (@Transfer.Prog.models_push q22 ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I) (fun i => ⟨PUnit.unit, font⟩) (fun i => q23 i) q26 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q28 :);
        have q30 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet.Expr font ρ.2) (fun ρ => plate ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (exprs (tgt I))
        (fun i => ⟨PUnit.unit, q23 i⟩) q25 q29 :); (Transfer.doneBase q22 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q31 :)
      let q45 := ieval (lettersAt I) i
      have q46 := @ite_internal (fixed ℤ) (q45 = k) (Classical.propDecidable (q45 = k)) 1 0
      have q47 := @icond._proof_1 (fixed ℤ) (truthData (q45 = k)) 1 0
      have q58 := fun (q49 : ShelfModel.Stage) => have q56 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 I q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q50
        (@Transfer.Prog.models_empty q49) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Key font) q52 (@Transfer.Prog.rep_readType q49 _ _ _ _
        (@Transfer.Prog.models_push q49 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q49) (@Transfer.tr_std q49 _ _))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :);
        have q55 := (@Transfer.Prog.fits q49 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Alphabet.Key font) (fun ρ => slug ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I q9)
        (fun i => ⟨PUnit.unit, q50 i⟩) q52 q54 :); (Transfer.doneBase q49 _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q56 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q77 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q75 := (fun (q7 : ShelfModel.Sample → Alphabet.Key font)
        (q8 : Rep q5.stage k q7) => have q73 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Key.tag._proof_1 letters k) _ (@Transfer.Prog.models_push _ _ _ q9 _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ _ _))
        (@Rep.reidx _ q9 _ k q7 q8 q10)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => font.Tag) (tags letters) _ (Key.tag k) _ (fun i => (q7 (q10.run i)).tag) (@Transfer.Prog.models_empty q10.stage) q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) q15 (Rep.reidx (Rep.reidx q3 q5) q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Alphabet font) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 I) _ q19 :); have q21 := (@Transfer.Prog.models_push q10.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I) (fun i => ⟨PUnit.unit, font⟩) (fun i => q2 (q5.run
        (q10.run i))) q18 q20 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q19 :); have q35 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) (exprs (tgt I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters)
        (tgt I)) (stamp I) (fun i => ⟨⟨PUnit.unit, font⟩, q2 (q5.run (q10.run i))⟩) (fun i => plate (q2 (q5.run (q10.run i)))) q21 q34 :); have q36 := (@Transfer.Prog.models_push q10.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2.Tag) (tags letters) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs
        (tgt I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I)) (stamp I)) (Key.tag k)
        (fun i => ⟨⟨⟨PUnit.unit, font⟩, q2 (q5.run (q10.run i))⟩, plate (q2 (q5.run (q10.run i)))⟩) (fun i => (q7 (q10.run i)).tag) q35 q14 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.time._proof_1 letters k) _
        (@Transfer.Prog.models_push _ _ _ q9 _ k _ _ q18 (@Rep.reidx _ q9 _ k q7 q8 q10)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Key.time k) _ (fun i => (q7 (q10.run i)).time) q36 q37 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.store._proof_1 letters k) _ (@Transfer.Prog.models_push _ _ _ q9 _ k _ _ q18 (@Rep.reidx _ q9 _ k q7 q8 q10)) :); have q40 := (@Transfer.Prog.models_push q10.stage
        ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) × ρ.1.1.2.Tag) × ℝ) (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (stores letters) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) × ρ.1.1.2.Tag) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ =>
        ρ.1.1.2.Tag) (tags letters) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (exprs (tgt I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target)
        (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt I)) (stamp I)) (Key.tag k)) (Key.time k)) (Key.store k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, font⟩, q2 (q5.run
        (q10.run i))⟩, plate (q2 (q5.run (q10.run i)))⟩, (q7 (q10.run i)).tag⟩, (q7 (q10.run i)).time⟩) (fun i => (q7 (q10.run i)).store) q38 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q40 :);
        have q42 := (@Transfer.Prog.models_push ((q10.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (((fun ρ => font.Coef ρ.1.2 ρ.2) : ((_ : (_ : PUnit.{1}) × font.Tag) × Type → Type)) :) (((coefs (Key.tag k)
        (tgt I)) : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Tag) (tags letters) Transfer.Prog.empty
        (Key.tag k)) I) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × font.Tag) × Type))) :) ((q13 : (Coef (Key.tag k) (tgt I))) :) (((fun i => ⟨⟨PUnit.unit, (q7 (q10.run i)).tag⟩, q2 (q5.run
        (q10.run i))⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × font.Tag) × Type)) :) (((fun i => DFunLike.coe (plate (q2 (q5.run
        (q10.run i)))) { tag := (q7 (q10.run i)).tag, time := (q7 (q10.run i)).time, store := (q7
                           (q10.run i)).store }) : ((i : ShelfModel.Sample) → font.Coef { tag := (q7 (q10.run i)).tag, time := (q7 (q10.run i)).time, store := (q7 (q10.run i)).store : Alphabet.Key font }.tag (q2 (q5.run
        (q10.run i))))) :) q16 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q42 q12 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@dot._proof_1 (Key.tag k) I q13 i) _ q43 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℤ) :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q19 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Key font) q19
        (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :); have q61 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I q9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q9) (lettersAt I) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q10.run i))⟩, Alphabet.Key font⟩) (fun i =>
        slug (q2 (q5.run (q10.run i)))) q60 q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q11 q61 q12 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 (lettersAt I) i) _ q62 :);
        have q64 := (Transfer.tr_eq _ _ q45 _ _ _ q63 (Rep.reidx q8 q10) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q45 = k)) _ (fun i => slug (q2 (q5.run (q10.run i))) (q11 i) = q7
        (q10.run i)) q48 (Transfer.rep_truthData _ _ q64) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℤ) _ 1 _ (fun i => 1) q65 (@Transfer.tr_std q10.stage ℤ 1) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) (fixed ℤ) _ 0 _ (fun i => 0) q66 (@Transfer.tr_std q10.stage ℤ 0) :); have q68 := (Transfer.rep_rewrite _ _ _ q46 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q67) :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 _ (q6
        (q10.run q69)) (q7 (q10.run q69)) (q11 q69) :); have q72 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (dot q13 i) _ _ _ q44 q68) q71 :); (Transfer.doneBase q10.stage _ q72 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q3 q5) q73 :) :); (Transfer.dischargeFixed _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q75 :) :);
        (Transfer.dischargeProof _ _ _ hi _ q4 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); clear I stamp_entry hi k i; intro I hi k i)
  rw [plate,dif_pos hi]
  rfl

lemma stamp_support [HFinite I] (k : Key letters) (m : k ∈ (stamp I).support) :
    ∃ i, lettersAt I i = k := by
  by_contra! e
  apply Expr.mem_support.mp m
  exact coef_ext (fun i => by simp [stamp_entry,e])

lemma time_at (i : I) : Key.time (lettersAt I i) = 0 := by
  (suffices q0 : ∀ {I : Type} (i : I), (slug I i).time = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := keys letters
      let q8 := ieval (lettersAt I) i
      have q19 := fun (q10 : ShelfModel.Stage) => have q17 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 I q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q11
        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Key font) q13 (@Transfer.Prog.rep_readType q10 _ _ _ _
        (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 _ _))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
        have q16 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Alphabet.Key font) (fun ρ => slug ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I q7)
        (fun i => ⟨PUnit.unit, q11 i⟩) q13 q15 :); (Transfer.doneBase q10 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q17 :)
      have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Alphabet font) :); have q20 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Key font) q20 (@Transfer.Prog.rep_readType _ _ _ _ _ q9) :); have q23 := (@Transfer.Prog.models_push q4.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) q7) (lettersAt I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Alphabet.Key font⟩) (fun i => slug (q2 (q4.run i))) q22 q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ q5 q23 q6 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 (lettersAt I) i) _ q24 :); have q26 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Key ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) q8 (fun i => ⟨PUnit.unit, font⟩) (fun i => slug (q2 (q4.run i)) (q5 i)) q9 q25 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.time._proof_1 letters q8) _ q26 :); have q28 := (Transfer.tr_eq _ _ (Key.time q8) _ _ _ q27 (@Transfer.tr_std q4.stage ℝ 0) :); have q30 := (fun (q29 : ShelfModel.Sample) => @q0
        (q2 (q4.run q29)) (q5 q29) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.discharge _ _ _ _ _ q3 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
      exact Transfer.doneClose _ _ q35); clear I time_at i; intro I i); unfold slug; split <;> rfl

lemma letters_inj [hi : HFinite I] : Function.Injective (lettersAt I) := by
  intro x y e; (suffices q0 : ∀ {I : Type} [hi : Finite I] ⦃x y : I⦄, slug I x = slug I y → x = y from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q13 := keys letters
                   let q14 := lettersAt I
                   have q26 := fun (q17 : ShelfModel.Stage) => have q24 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 I q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q18
                     (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Alphabet.Key font) q20 (@Transfer.Prog.rep_readType q17 _ _ _ _
                     (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17) (@Transfer.tr_std q17 _ _))) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
                     have q23 := (@Transfer.Prog.fits q17 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Alphabet.Key font) (fun ρ => slug ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
                     (NSA.Arr I q13) (fun i => ⟨PUnit.unit, q18 i⟩) q20 q22 :); (Transfer.doneBase q17 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q24 :)
                   have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q45 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q43 := (fun
                     (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run i))) (q9 : Rep q7.stage x q8) => have q41 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q10.run i))))
                     (q12 : Rep q10.stage y q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                     (Rep.reidx (Rep.reidx q3 q5) q7) q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Alphabet.Key font) q15 (@Transfer.Prog.rep_readType _ _ _ _ _
                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ _ _))) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q15 :);
                     have q28 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard
                     (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q13) q14 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run i)))⟩, Alphabet.Key font⟩) (fun i => slug (q2 (q5.run
                     (q7.run (q10.run i))))) q16 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ x _ (fun i => q8 (q10.run i)) q28 (Rep.reidx q9 q10) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@ieval._proof_1 I q13 q14 x) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ y _ q11 q28 q12 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q13 q14 y) _ q31 :);
                     have q33 := (Transfer.tr_eq _ _ (ieval q14 x) (ieval q14 y) _ _ q30 q32 :); have q40 := (fun (q34 : Reidx q10.stage) (q35 : ∀ (i : ShelfModel.Sample), slug (q2 (q5.run (q7.run (q10.run (q34.run i))))) (q8 (q10.run
                     (q34.run i))) = slug (q2 (q5.run (q7.run (q10.run (q34.run i))))) (q11 (q34.run i))) => have q38 := (fun (q36 : ShelfModel.Sample) => @q0 _ (q6 (q7.run (q10.run (q34.run q36)))) _ _ (q35 q36) :);
                     have q39 := (Transfer.finish _ _ (@Transfer.tr_eq _ I _ x y _ _ (@Rep.reidx _ I _ x _ (Rep.reidx q9 q10) q34) (@Rep.reidx _ I _ y q11 q12 q34)) q38 :); (Transfer.doneBase q34.stage _ q39 :) :);
                     (Transfer.dischargeProof _ _ _ e _ q33 q40 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q5) q7) q41 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q43 :) :);
                     (Transfer.dischargeProof _ _ _ hi _ q4 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
                   exact Transfer.doneClose _ _ q48); clear I letters_inj hi x y e; intro I hi x y e); exact slug_inj I e

def trays (I : NSA.Obj.{0}) : I ⟶ᵢ HFinset (keys letters) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Finset (Alphabet.Key font)) (fun ρ i => {slug (delta% ρ.2) i}) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I
    (HFinset (keys letters))) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q12 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys letters) _ (fun i => Alphabet.Key font) (@Transfer.Prog.models_empty q1)
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Finset ρ.2) _ _ q5 :); have q10 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (HFinset (keys letters)) _ (fun i => Finset (Alphabet.Key font)) q4 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Finset (Alphabet.Key font)) (fun ρ i => {slug ρ.2 i}) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I (HFinset (keys letters))) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q10 :)
       exact Transfer.doneClose _ _ q12))

lemma trays_eq (i : I) : trays I i = {lettersAt I i} := by (suffices q0 : ∀ {I : Type} (i : I), Eq (α := Finset (Alphabet.Key font)) ((fun (i : I) => ({slug I i} : Finset (Alphabet.Key font))) i) {slug I i} from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q7 := keys letters
                                                               let q8 := HFinset q7
                                                               have q24 := fun (q13 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Key font)
                                                                 (@Transfer.Prog.models_empty q13) (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13)
                                                                 (@Transfer.tr_std q13 _ _))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :); have q22 := (fun (q14 : ShelfModel.Sample → Type)
                                                                 (q15 : Rep q13 I q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q14 (@Transfer.Prog.models_empty q13) q15 :);
                                                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Finset (Alphabet.Key font)) q16 q18 :);
                                                                 have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Finset
                                                                 (Alphabet.Key font)) (fun ρ i => {slug ρ.2 i}) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I q8) (fun i =>
                                                                 ⟨PUnit.unit, q14 i⟩) q16 q20 :); (Transfer.doneBase q13 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q22 :)
                                                               have q29 := @HFinset.instSingletonEl._proof_1 q7 (ieval (lettersAt I) i)
                                                               have q40 := fun (q31 : ShelfModel.Stage) => have q38 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 I q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ I _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _
                                                                 (fun i => Alphabet.Key font) q34 (@Transfer.Prog.rep_readType q31 _ _ _ _ (@Transfer.Prog.models_push q31 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31)
                                                                 (@Transfer.tr_std q31 _ _))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Type)
                                                                 (fun ρ => ρ.2 → Alphabet.Key font) (fun ρ => slug ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (NSA.Arr I q7) (fun i =>
                                                                 ⟨PUnit.unit, q32 i⟩) q34 q36 :); (Transfer.doneBase q31 _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q38 :)
                                                               have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q50 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
                                                                 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _
                                                                 (fun i => Alphabet.Key font) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                 (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std _ _ _))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :);
                                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Finset (Alphabet.Key font)) q9 q11 :);
                                                                 have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q9 :); have q26 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1)
                                                                 (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q8) (trays I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Finset (Alphabet.Key font)⟩) (fun i i_1 =>
                                                                 {slug (q2 (q4.run i)) i_1}) q12 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q5 q26 q6 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@ieval._proof_1 I q8 (trays I) i) _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Key font) q9
                                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std _ _ _))) :);
                                                                 have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q9 :); have q42 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type) × Type 1)
                                                                 (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr I q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q7) (lettersAt I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Alphabet.Key font⟩) (fun i => slug (q2
                                                                 (q4.run i))) q30 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q5 q42 q6 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7
                                                                 (lettersAt I) i) _ q43 :); have q45 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
                                                                 (GermKit.U.standard (Type 1)) Transfer.Prog.empty q7) (ieval (lettersAt I) i) (fun i => ⟨PUnit.unit, Alphabet.Key font⟩) (fun i => slug (q2 (q4.run i)) (q5 i)) q10 q44 :);
                                                                 have q46 := (Transfer.tr_eq _ _ (ieval (trays I) i) _ _ _ q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q45) :); have q48 := (fun (q47 : ShelfModel.Sample) => @q0 (q2
                                                                 (q4.run q47)) (q5 q47) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.discharge _ _ _ _ _ q3 q50 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
                                                               exact Transfer.doneClose _ _ q53); clear I trays_eq i; intro I i); rfl

lemma stamp_light [D.Small I] : D.Light (stamp I).support := by
  have := D.small_hFinite I
  refine light_mono (light_gather (f := trays I) (fun _ => by rw [trays_eq]; infer_instance)) ?_
  intro k m
  obtain ⟨i,rfl⟩ := stamp_support k m
  exact (mem_gather inferInstance).mpr ⟨i,by simp [trays_eq]⟩

/-- Budgeted expression with identity scan on `selfLine`. -/
def generic (p : Plate h X) (A : Wire D) : Sigil p A :=
  ⟨stamp A.ix,by
    have := D.small_hFinite A.ix
    refine ⟨⟨stamp_light,?_⟩,fun k t j => small_dot.mpr (stamp_dot k t j)⟩
    intro k m
    obtain ⟨i,rfl⟩ := stamp_support k m
    exact ⟨trivial,by rw [time_at]; (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                     have q6 := fun (q1 : ¬Scale.Mod D 0) => Tropic.Step.cmp_z q3 (v D) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                     exact Classical.byContradiction q6)⟩⟩

lemma legal_generic : Legal (generic p) := by unfold generic; exact fun I => plot_fun fun J r x a => plot_subtype_mk (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet.Expr font ρ.2) (fun ρ => plate ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J) (Plot.app (Wire.legal_ix J) ‹Plot x›)))

abbrev selfLine (A : Wire D) : Line A := lettersAt A.ix

lemma scan_generic :
    scan (selfLine A) (generic p A) = Hom.id _ := by
  have := D.small_hFinite A.ix
  suffices form (selfLine A) (generic p A) = Little.id A by rw [scan,this,run_id]
  refine MatZ.eq_of_entries fun i j => Subtype.ext ?_
  simp [form_apply,selfLine,generic,stamp_entry,letters_inj.eq_iff,Little.id,
    MatZ.id_entry,apply_ite]

end OAI.NumberTheory.EllipticRank.PlateBuild
