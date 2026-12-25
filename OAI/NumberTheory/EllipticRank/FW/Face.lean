-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FW.Joint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Scene
variable {p : (fixed Stage)}

def Fresh (s : Scene p) := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n fog = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s)
def count (s : Scene p) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Shape.count (delta% ρ.2).toShape) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) s) (fixed ℝ) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                                       (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                       (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.count ρ.2.toShape) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :);
                                       (Transfer.doneBase q4.stage _ q9 :) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                       have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                     exact Transfer.doneClose _ _ q15))

theorem count_fog (s : Scene p) : (s.fill F).count = s.count := by
  (suffices q0 : ∀ {p : Stage} (s : Board p), Shape.count (Board.push s fog (Stage.full p fog)).toShape = Shape.count s.toShape from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
      have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q18 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Board (q10 (q12.run i))) (q14 : Rep q12.stage
        (fill s F) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Board ρ.2) q8 _ (fill s F) _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.count ρ.2.toShape) _ (fixed ℝ) _ q16 (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q17 :) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q19 :); (Transfer.discharge _ _ _ _ _ q20 q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q21 :)
      have q46 := fun (q32 : ShelfModel.Stage) => have q44 := (fun (q33 : ShelfModel.Sample → Stage) (q34 : Rep q32 p q33) => have q41 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → Board (q33 (q35.run i)))
        (q37 : Rep q35.stage s q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q33 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q34 q35) :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Board ρ.2) q8 _ s _ q36 q38 q37 :); have q40 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.count ρ.2.toShape) _ (fixed ℝ) _ q39 (@Transfer.tr_std q35.stage Type ℝ) :); (Transfer.doneBase q35.stage _ q40 :) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q42 :); (Transfer.discharge _ _ _ _ _ q43 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stage) q44 :)
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q52 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Board (q2 (q5.run i))) (q7 : Rep q5.stage s q6) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p F) _
        (@Transfer.Prog.models_push _ _ _ _ _ F _ _ q24 (@Transfer.tr_std _ _ _)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ q6 q24 q7 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ F _
        (fun i => fog) q26 (@Transfer.tr_std q5.stage Hue fog) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (width p F) _ (fun i => Stage.full (q2 (q5.run i)) fog) q27 q25 :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s F (width p F)) _ q28 :); have q30 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Stage) q4 Transfer.Prog.empty p) (fill s F) (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun i => Board.push (q6 i) fog (Stage.full (q2 (q5.run i)) fog)) q24 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q23) _ q30 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q26 :); have q48 := (Transfer.tr_eq _ _ (count (fill s F)) (count s) _ _ q31 q47 :); have q50 := (fun
        (q49 : ShelfModel.Sample) => @q0 (q2 (q5.run q49)) (q6 q49) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q48 q50) :) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q53 :); (Transfer.discharge _ _ _ _ _ q54 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q55 :)
      exact Transfer.doneClose _ _ q57); clear p count_fog s; intro p s)
  simp [Shape.count]

theorem Fresh.fill {s : Scene p} (h : s.Fresh) {i} (ne : i ≠ F) : (s.fill i).Fresh := by
  (suffices q0 : ∀ {p : Stage} {s : Board p}, s.n fog = 0 → ∀ {i : Hue}, ¬i = fog → (Board.push s i (Stage.full p i)).n fog = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2.n fog = 0) _ _ q8 :); have q32 := (fun (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample), (q5 (q10.run i)).n fog = 0) => have q30 := (fun (q12 : ShelfModel.Sample → Hue) (q13 : Rep q10.stage i q12) =>
        have q14 := (Transfer.tr_eq _ _ _ _ _ _ q13 (@Transfer.tr_std q10.stage Hue fog) :); have q28 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), ¬q12 (q15.run i) = fog) => have q17 := (Transfer.Prog.models_push _
        (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q5 (q10.run (q15.run i))) q17
        (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q5 q6 q10) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q12 (q15.run i)) q18 (Rep.reidx q13 q15) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (width._proof_1 p i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q17 (Rep.reidx q13 q15)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (width p i) _ (fun i => Stage.full (q2 (q4.run (q10.run (q15.run i))))
        (q12 (q15.run i))) q19 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i (width p i)) _ q21 :); have q23 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) (Scene.fill s i) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q15.run i)))⟩) (fun i => Board.push (q5 (q10.run (q15.run i))) (q12 (q15.run i)) (Stage.full (q2 (q4.run (q10.run (q15.run i)))) (q12
        (q15.run i)))) q17 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = 0) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => q0 (q11 (q15.run q25)) (q16 q25) :); have q27 := (Transfer.finish (Fresh
        (Scene.fill s i)) _ q24 q26 :); (Transfer.doneBase q15.stage _ q27 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_not _ _ q14) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type Hue) q30 :) :);
        (Transfer.dischargeProof _ _ _ h _ q9 q32 :) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Board ρ.2) _ _ q34 :); (Transfer.discharge _ _ _ _ _ q35 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q36 :)
      exact Transfer.doneClose _ _ q38); clear p fill s h i ne; intro p s h i ne); rwa [Board.push_off _ _ _ _ (Ne.symm ne)]

end Scene

theorem red_nf : R ≠ F := by (suffices q0 : ¬red = fog from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first Hue red) (@Transfer.tr_std ShelfModel.Stage.first Hue fog)
                                 exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); decide
theorem blue_nf : B ≠ F := by (suffices q0 : ¬blue = fog from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first Hue blue) (@Transfer.tr_std ShelfModel.Stage.first Hue fog)
                                  exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); decide
theorem mark_nf : M ≠ F := by (suffices q0 : ¬mark = fog from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first Hue mark) (@Transfer.tr_std ShelfModel.Stage.first Hue fog)
                                  exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); decide

namespace Cube
variable {p : (NSA.fixed Stage)} (a : Cube p V)

theorem fresh_clear (s : Scene p) (h : s.Fresh) :
    |(a.store s).dim - a.unit| ≤ a.δ := a.clear s h

theorem fog_bill (s : Scene p) (h : s.Fresh) :
    a.signal * G.res s.count - 2 * a.δ ≤ (a.drop s F).dim ∧
    (a.drop s F).dim ≤ a.signal * G.res s.count + 3 * a.δ := by
  have t : |(a.store (s.fill F)).dim - (a.unit - a.signal * G.res (s.fill F).count)| ≤ a.δ :=
    a.mist _ (by (suffices q0 : ∀ {p : Stage} (s : Board p), (Board.push s fog (Stage.full p fog)).n fog = Stage.spec p from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                       (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                       have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p F) _ (@Transfer.Prog.models_push _ _ _ _ _ F _ _ q7 (@Transfer.tr_std _ _ _)) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
                       (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :);
                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ F _ (fun i => fog) q9 (@Transfer.tr_std q4.stage Hue fog) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p F) _
                       (fun i => Stage.full (q2 (q4.run i)) fog) q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s F (width p F)) _ q11 :); have q13 := (@Transfer.Prog.models_push q4.stage
                       ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (Scene.fill s F) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Board.push (q5 i) fog (Stage.full (q2
                       (q4.run i)) fog)) q7 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = Stage.spec ρ.1.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 (q4.run q15)) (q5 q15) :);
                       (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q14 q16) :) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                       have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q19 :); (Transfer.discharge _ _ _ _ _ q20 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                     exact Transfer.doneClose _ _ q23); clear p a fog_bill s h; intro p s); simp [Stage.full])
  rw [s.count_fog] at t
  constructor <;> linarith only [abs_le.mp (a.fresh_clear s h),abs_le.mp t,
    (a.drop_bill s F).1,(a.drop_bill s F).2]

/-- Completing a non-fog color at empty fog is almost injective. -/
theorem ride_lower {s : Scene p} (h : s.Fresh) {i} (nf : i ≠ F)
    {U : V.Sub} (le : U ≤ a.store s) :
    U.dim - 3 * a.δ ≤ ((a.ride s i).image U).dim := by
  have t : (U ⊓ (a.ride s i).ker).dim ≤ (a.drop s i).dim :=
    Sub.dim_mono (inf_le_inf le le_rfl)
  linarith only [t,(a.drop_bill s i).2,
    (abs_le.mp (a.fresh_clear s h)).2,
    (abs_le.mp (a.fresh_clear (s.fill i) (h.fill nf))).1,
    (a.ride s i).dim_inf_ker_add_image U]

/-- The fog kernel pushed forward by completion along `i`.
At empty fog and `i ≠ F` this retains (up to small error) the
`signal * count` dimension. Compare two such arms at the final
vertex of a square in distinct non-fog colors. -/
def arm (s : Scene p) (i : Color) : V.Sub := (a.ride s i).image (a.drop s F)

theorem arm_bill {s : Scene p} (h : s.Fresh) {i} (nf : i ≠ F) :
    a.signal * G.res s.count - 5 * a.δ ≤ (a.arm s i).dim ∧
    (a.arm s i).dim ≤ a.signal * G.res s.count + 3 * a.δ := by
  unfold arm
  constructor
  · linarith only [(a.fog_bill s h).1,
      a.ride_lower h nf (show a.drop s F ≤ a.store s from inf_le_left)]
  · exact (Hom.dim_image_le ..).trans (a.fog_bill s h).2

def double (s : Scene p) (i j) := (a.ride (s.fill i) j).comp (a.ride s i)

theorem double_comm (s i j) (ne : i ≠ j) :
    a.double s i j = a.double s j i := a.ride_comm _ _ _ ne

theorem double_lower {s : Scene p} (h : s.Fresh) {i j} (hi : i ≠ F) (hj : j ≠ F)
    {U : V.Sub} (le : U ≤ a.store s) :
    U.dim - 6 * a.δ ≤ ((a.double s i j).image U).dim := by
  have le' : (a.ride s i).image U ≤ a.store (s.fill i) :=
    (Hom.image_mono _ le).trans (a.ride_in s i)
  rw [double,Hom.image_comp]
  linarith only [a.ride_lower h hi le,a.ride_lower (h.fill hi) hj le']

/-- Any face forces common incidence. -/
theorem common_lower {s : Scene p} (h : s.Fresh) {i j} (hi : i ≠ F) (hj : j ≠ F)
    (ne : i ≠ j) :
    a.signal * G.res s.count - 8 * a.δ ≤
      (a.arm (s.fill i) j ⊓ a.arm (s.fill j) i).dim := by
  have incl {k} (l) (hk : k ≠ F) :
      (a.double s k l).image (a.drop s F) ≤ a.arm (s.fill k) l := by
    rw [double,Hom.image_comp]
    exact Hom.image_mono _ (a.ride_drop s k F hk)
  refine le_trans ?_ (Sub.dim_mono (le_inf (incl j hi)
    (by rw [a.double_comm _ _ _ ne]; exact incl i hj)))
  linarith only [(a.fog_bill s h).1,
    a.double_lower h hi hj (show a.drop s F ≤ a.store s from inf_le_left)]

/-- For intersection upper bound: pull the would-be arm source (fog kernel
at intermediate vertex) back to starting vertex. This retains nearly all
arm dimension since cokernel small. See `common_paid`: comparing dimension
of sums reduces arm intersection cost to pull intersection cost. -/
def pull (s : Scene p) (i : Color) :=
  a.store s ⊓ (a.ride s i).preimage (a.drop (s.fill i) F)

theorem double_pull (s i j) :
    (a.double s i j).image (a.pull s i) ≤ a.arm (s.fill i) j := by
  rw [double,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr inf_le_right)

theorem pull_dim (s i j) : (a.arm (s.fill i) j).dim - a.δ ≤ (a.pull s i).dim := by
  refine le_trans ?_ ((a.ride s i).dim_image_le _)
  rw [pull, Hom.image_inf_preimage, arm]
  let X := (a.ride s i).image (a.store s)
  let K := a.drop (s.fill i) F
  have le : X ⊔ K ≤ a.store (s.fill i) :=
    sup_le (a.ride_in s i) inf_le_left
  have cost : (a.store (s.fill i)).dim - X.dim ≤ a.δ := a.ride_short s i
  change ((a.ride (s.fill i) j).image K).dim - a.δ ≤ (X ⊓ K).dim
  linarith only [cost,Sub.dim_mono le,(a.ride (s.fill i) j).dim_image_le K,
    X.dim_inf_add_sup K]

theorem common_paid {s : Scene p} (h : s.Fresh) {i j} (hi : i ≠ F) (hj : j ≠ F)
    (ne : i ≠ j) :
    (a.arm (s.fill i) j ⊓ a.arm (s.fill j) i).dim ≤
      (a.pull s i ⊓ a.pull s j).dim + 8 * a.δ := by
  have le : a.pull s i ⊔ a.pull s j ≤ a.store s := sup_le inf_le_left inf_le_left

  have sup_in : (a.double s i j).image (a.pull s i ⊔ a.pull s j) ≤
      a.arm (s.fill i) j ⊔ a.arm (s.fill j) i := by
    rw [Hom.image_sup]
    exact sup_le_sup (a.double_pull ..)
      (by rw [a.double_comm _ _ _ ne]; exact a.double_pull ..)
  linarith only [a.pull_dim s i j,a.pull_dim s j i,a.double_lower h hi hj le,
    Sub.dim_mono sup_in,Sub.dim_inf_add_sup (a.pull s i) (a.pull s j),
    Sub.dim_inf_add_sup (a.arm (s.fill i) j) (a.arm (s.fill j) i)]

theorem fog_pull (s i) (nf : i ≠ F) :
    (a.ride s F).image (a.pull s i) ≤ a.drop (s.fill F) i := by
  have in_store : (a.ride s F).image (a.pull s i) ≤ a.store (s.fill F) :=
    (Hom.image_mono _ (show a.pull s i ≤ a.store s from inf_le_left)).trans (a.ride_in ..)
  refine le_inf in_store ?_
  rw [Hom.image_le, Hom.ker, ← Hom.preimage_comp,
    a.ride_comm _ _ _ (Ne.symm nf), Hom.preimage_comp]
  exact le_trans (show a.pull s i ≤ (a.ride s i).preimage (a.drop (s.fill i) F) from inf_le_right)
    (Hom.preimage_mono _ inf_le_right)

/-- Red-blue upper bound. The pull intersection is sent by fog
completion to a joint kernel (small by `joint`), while the kernel cost
of this completion is governed by the initial count. -/
theorem common_upper {s : Scene p} (h : s.Fresh) (state : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n red = 0 ∧ (delta% ρ.2).n blue = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s))) :
    (a.arm (s.fill R) B ⊓ a.arm (s.fill B) R).dim ≤
      a.signal * G.res s.count + 12 * a.δ := by
  refine (a.common_paid h red_nf blue_nf red_blue).trans ?_
  let J := a.pull s R ⊓ a.pull s B
  have null : J ⊓ (a.ride s F).ker ≤ a.drop s F :=
    inf_le_inf ((show J ≤ a.pull s R from inf_le_left).trans inf_le_left) le_rfl
  have inR : (a.ride s F).image J ≤ a.drop (s.fill F) R :=
    (Hom.image_mono _ (show J ≤ a.pull s R from inf_le_left)).trans (a.fog_pull _ _ red_nf)
  have inB : (a.ride s F).image J ≤ a.drop (s.fill F) B :=
    (Hom.image_mono _ (show J ≤ a.pull s B from inf_le_right)).trans (a.fog_pull _ _ blue_nf)
  have im : ((a.ride s F).image J).dim ≤ a.δ := by
    refine le_trans (Sub.dim_mono ?_) (a.joint (s.fill F)
      (by (suffices q0 : ∀ {p : Stage} {s : Board p}, s.n red = 0 ∧ s.n blue = 0 → (Board.push s fog (Stage.full p fog)).n red = 0 ∧ (Board.push s fog (Stage.full p fog)).n blue = 0 ∧ (Board.push s fog
             (Stage.full p fog)).n fog = Stage.spec p from (by
              set_option backward.isDefEq.respectTransparency false in
              have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q23 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n red = 0 ∧ ρ.2.n blue = 0) _ _ q8 :); have q22 := (fun (q10 : Reidx q4.stage)
                (q11 : ∀ (i : ShelfModel.Sample), (q5 (q10.run i)).n red = 0 ∧ (q5 (q10.run i)).n blue = 0) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i)))
                (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p F) _ (@Transfer.Prog.models_push _ _ _ _ _ F _ _ q12 (@Transfer.tr_std _ _ _)) :);
                have q14 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                (NSA.fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q5 (q10.run i)) q12 (@Rep.reidx _ _ _ s q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ F _ (fun i => fog) q14
                (@Transfer.tr_std q10.stage Hue fog) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p F) _ (fun i => Stage.full (q2 (q4.run (q10.run i))) fog) q15 q13 :);
                have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s F (width p F)) _ q16 :); have q18 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType
                ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
                (Scene.fill s F) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Board.push (q5 (q10.run i)) fog (Stage.full (q2 (q4.run (q10.run i))) fog)) q12 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                ρ.2.n red = 0 ∧ ρ.2.n blue = 0 ∧ ρ.2.n fog = Stage.spec ρ.1.2) _ _ q18 :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q11 q20)) :); (Transfer.doneBase q10.stage _ q21 :) :);
                (Transfer.dischargeProof _ _ _ state _ q9 q22 :) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (Transfer.Prog.rep_readType _
                (fun ρ => Board ρ.2) _ _ q24 :); (Transfer.discharge _ _ _ _ _ q25 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q26 :)
              exact Transfer.doneClose _ _ q28); clear p a common_upper s h state J null inR inB; intro p s state); simp [state.1,state.2,Stage.full]))
    exact le_inf inB (inR.trans inf_le_right)
  change J.dim + _ ≤ _
  linarith only [im,Sub.dim_mono null,(a.ride s F).dim_inf_ker_add_image J,
    (a.fog_bill s h).2]

end Cube
end OAI.NumberTheory.EllipticRank.FW
