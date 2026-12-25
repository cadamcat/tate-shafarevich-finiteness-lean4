-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Flags.Joint

public section

namespace OAI.NumberTheory.RankCircuits
namespace Arena.Joint

open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj} {X Y : V.Pt} (j : X.Apt Y)

theorem peel (q : g.R → g.R → Prop) {p} (hp : j.AE p) :
    j.AE (fun x y => p x y → q x y) → j.AE q :=
  j.mp hp

theorem last (q : g.R → g.R → Prop) :
    (∀ x y, q x y) → j.AE q :=
  j.of_all

theorem scalarLE {a f b k} (hf : j.Stat a f) (hk : j.Stat b k) (h : a ≤ b) :
    j.AE (fun x y => k x y ≤ f x y) → j.AE (fun x y => f x y = k x y) :=
  fun gt => j.ae_mono (j.strict hk hf gt h) (fun _ _ => Eq.symm)

theorem scalarEq {a f b k} (hf : j.Stat a f) (hk : j.Stat b k) (h : a = b) :
    j.AE (fun x y => k x y ≤ f x y) → j.AE (fun x y => f x y = k x y) :=
  j.scalarLE hf hk h.le

end Arena.Joint






























end OAI.NumberTheory.RankCircuits
