/-
  T330 piece 413. found/Pnp413 -- the depth induction for bounded-depth circuits: Pnp412.layer
  repeated once per parameter triple (route W: fifty-fifth piece).

  A parameter list ps of triples (k, w', d) is admissible for L leaves from n variables and leaf
  width w (Ok L n w ps) when, at every step, n = k + (w' + 1) + d and
  L * (8 w (k + (w' + 1)))^(w' + 1) < d^(w' + 1), the next step starting from k + (w' + 1)
  variables and width w'. A layered circuit with t + |ps| levels, consistent leaf terms of width at
  most w on the variables below n and at most L leaves then becomes, after |ps| restrictions, a
  circuit g with t levels, leaf width at most wEnd w ps on the variables below nEnd n ps, at most L
  leaves, and a map r of assignments with evC b g = evC (r b) f for every b.
    * Ok, nEnd, wEnd;
    * layers.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp412

namespace Found.Pnp413

open Found.Pnp350 (Cst)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp393 (extV)
open Found.Pnp412 (G LP layer)

/-- Admissible parameters (k, w', d) for L leaves, n variables and leaf width w. -/
def Ok (L : Nat) : Nat -> Nat -> List (Nat × Nat × Nat) -> Prop
  | _, _, [] => True
  | n, w, p :: ps => n = p.1 + (p.2.1 + 1) + p.2.2 /\
      L * (8 * w * (p.1 + (p.2.1 + 1))) ^ (p.2.1 + 1) < p.2.2 ^ (p.2.1 + 1) /\
      Ok L (p.1 + (p.2.1 + 1)) p.2.1 ps

/-- The number of variables left after the restrictions of ps. -/
def nEnd : Nat -> List (Nat × Nat × Nat) -> Nat
  | n, [] => n
  | _, p :: ps => nEnd (p.1 + (p.2.1 + 1)) ps

/-- The leaf width left after the restrictions of ps. -/
def wEnd : Nat -> List (Nat × Nat × Nat) -> Nat
  | w, [] => w
  | _, p :: ps => wEnd p.2.1 ps

/-- The leaf property: consistent, on the variables below n, width at most w. -/
def LW (n w : Nat) (u : Found.Pnp337.Term) : Prop :=
  Cst u /\ InS (fun x => x < n) u /\ u.length <= w

/-- The depth induction: |ps| layers removed by restrictions, the value kept along r. -/
theorem layers (L : Nat) (t : Nat) (bb : Bool) : forall (ps : List (Nat × Nat × Nat)) (n w : Nat) (f : LC),
    Lay (t + ps.length) bb f -> AllT (LW n w) f -> (lvD f).length <= L -> Ok L n w ps ->
    Exists fun g : LC => Exists fun r : (Nat -> Bool) -> (Nat -> Bool) =>
      Lay t bb g /\ AllT (LW (nEnd n ps) (wEnd w ps)) g /\ (lvD g).length <= L /\
      forall b, evC b g = evC (r b) f
  | [], _, _, f, hl, hP, hL, _ => ⟨f, fun b => b, hl, hP, hL, fun _ => rfl⟩
  | (k, w', d) :: ps, n, w, f, hl, hP, hL, hO => by
    have hn : n = k + (w' + 1) + d := hO.1
    have hsm : L * (8 * w * (k + (w' + 1))) ^ (w' + 1) < d ^ (w' + 1) := hO.2.1
    have hok : Ok L (k + (w' + 1)) w' ps := hO.2.2
    have hP' : AllT (fun u => Cst u /\ InS (fun x => x < k + (w' + 1) + d) u /\ u.length <= w) f := by
      rw [← hn]; exact hP
    have hsmall : (lvD f).length * (8 * w * (k + (w' + 1))) ^ (w' + 1) < d ^ (w' + 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hL) hsm
    have ⟨v, _, _, hlay, hLP, hlv, hev⟩ := layer f (t + ps.length) bb k (w' + 1) d w hl hP' hsmall
    have hP2 : AllT (LW (k + (w' + 1)) w') (G v f) := fun D hD u hu =>
      ⟨(hLP D hD u hu).1, (hLP D hD u hu).2.1, Nat.le_of_lt_succ (hLP D hD u hu).2.2⟩
    have ⟨g, r, h1, h2, h3, h4⟩ := layers L t bb ps (k + (w' + 1)) w' (G v f) hlay hP2 (Nat.le_trans hlv hL) hok
    exact ⟨g, fun b => extV v (r b), h1, h2, h3, fun b => (h4 b).trans (hev (r b))⟩

end Found.Pnp413

#print axioms Found.Pnp413.layers
