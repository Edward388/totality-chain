/-
  lib/ShufPath.lean — T46 shared library: (p, q)-shuffles as lattice paths (agent1 SC S4e, Eilenberg–Zilber).
  A shuffle is a Bool list with p entries true (a step in the first factor) and q entries false (a step in the
  second factor); sh n p lists all Bool lists of length n with p entries true. The identity shuffle idw p q is
  p steps true followed by q steps false. Sums over all shuffles:
    Shuf, falses, idw, sh            shuffles, the identity shuffle, the list of all shuffles
    shuf_idw, shuf0                  idw is a shuffle; the only (0, q)-shuffle is falses q
    sh_gt                            no shuffles with more true steps than steps
    sum_sh_zero                      Σ_(w ∈ sh (p+q) p) G w = 0 when G vanishes on (p, q)-shuffles
    sum_sh_one                       Σ_(w ∈ sh (p+q) p) F w = F (idw p q) when F vanishes on the other shuffles
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sum
import lang.SimpCup

namespace LibShufPath
open DetChain LibRing LibSum SimpCup

inductive Shuf : Nat → Nat → List Bool → Prop
  | nil : Shuf 0 0 []
  | t {p q : Nat} {w : List Bool} : Shuf p q w → Shuf (p + 1) q (true :: w)
  | f {p q : Nat} {w : List Bool} : Shuf p q w → Shuf p (q + 1) (false :: w)

def falses : Nat → List Bool
  | 0 => []
  | q + 1 => false :: falses q

def idw : Nat → Nat → List Bool
  | 0, q => falses q
  | p + 1, q => true :: idw p q

theorem shuf_falses : ∀ q, Shuf 0 q (falses q)
  | 0 => Shuf.nil
  | q + 1 => Shuf.f (shuf_falses q)

theorem shuf_idw : ∀ p q, Shuf p q (idw p q)
  | 0, q => shuf_falses q
  | p + 1, q => Shuf.t (shuf_idw p q)

theorem shuf0 : ∀ {q : Nat} {w : List Bool}, Shuf 0 q w → w = falses q
  | _, _, Shuf.nil => rfl
  | _, _, Shuf.f h => congrArg (List.cons false) (shuf0 h)

/-- all Bool lists of length n with p entries true. -/
def sh : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (sh n 0).map (List.cons false)
  | n + 1, p + 1 => (sh n p).map (List.cons true) ++ (sh n (p + 1)).map (List.cons false)

theorem sh_gt : ∀ n k : Nat, sh n (n + k + 1) = []
  | 0, k => by
    show sh 0 (0 + k + 1) = []
    rfl
  | n + 1, k => by
    show (sh n (n + 1 + k)).map (List.cons true) ++ (sh n (n + 1 + k + 1)).map (List.cons false) = []
    rw [succ_add' n k, sh_gt n k]
    show ([] : List (List Bool)).map (List.cons true) ++ (sh n (n + (k + 1) + 1)).map (List.cons false) = []
    rw [sh_gt n (k + 1)]
    rfl

variable {R : Type} (K : CRing R)

theorem sum_sh_zero0 : ∀ (q : Nat) (G : List Bool → R), (∀ w, Shuf 0 q w → G w = K.zero) →
    sum (toSemi K) G (sh (0 + q) 0) = K.zero
  | 0, G, h => by
    show K.add (G []) K.zero = K.zero
    rw [h [] Shuf.nil]; lib_ring
  | q + 1, G, h => by
    show sum (toSemi K) G ((sh (0 + q) 0).map (List.cons false)) = K.zero
    rw [sum_map]
    exact sum_sh_zero0 q (fun w => G (false :: w)) (fun w hw => h _ (Shuf.f hw))

theorem sum_sh_zero_step (p : Nat)
    (ih : ∀ (q : Nat) (G : List Bool → R), (∀ w, Shuf p q w → G w = K.zero) → sum (toSemi K) G (sh (p + q) p) = K.zero) :
    ∀ (q : Nat) (G : List Bool → R), (∀ w, Shuf (p + 1) q w → G w = K.zero) →
      sum (toSemi K) G (sh (p + 1 + q) (p + 1)) = K.zero
  | 0, G, h => by
    show sum (toSemi K) G ((sh p p).map (List.cons true) ++ (sh p (p + 0 + 1)).map (List.cons false)) = K.zero
    rw [sh_gt p 0, sum_append, sum_map]
    have e1 : sum (toSemi K) (fun a => G (true :: a)) (sh p p) = K.zero :=
      ih 0 (fun w => G (true :: w)) (fun w hw => h _ (Shuf.t hw))
    rw [e1]
    show K.add K.zero K.zero = K.zero
    lib_ring
  | q + 1, G, h => by
    show sum (toSemi K) G ((sh (p + 1 + q) p).map (List.cons true) ++ (sh (p + 1 + q) (p + 1)).map (List.cons false))
      = K.zero
    rw [sum_append, sum_map, sum_map]
    have e1 : sum (toSemi K) (fun a => G (true :: a)) (sh (p + 1 + q) p) = K.zero := by
      rw [succ_add' p q]; exact ih (q + 1) (fun w => G (true :: w)) (fun w hw => h _ (Shuf.t hw))
    rw [e1]
    rw [sum_sh_zero_step p ih q (fun w => G (false :: w)) (fun w hw => h _ (Shuf.f hw))]
    show K.add K.zero K.zero = K.zero
    lib_ring

/-- a sum over all (p, q)-shuffles of a function vanishing on shuffles is zero. -/
theorem sum_sh_zero : ∀ (p q : Nat) (G : List Bool → R), (∀ w, Shuf p q w → G w = K.zero) →
    sum (toSemi K) G (sh (p + q) p) = K.zero
  | 0 => sum_sh_zero0 K
  | p + 1 => sum_sh_zero_step K p (sum_sh_zero p)

theorem sum_sh_one0 : ∀ (q : Nat) (F : List Bool → R), (∀ w, Shuf 0 q w → w ≠ idw 0 q → F w = K.zero) →
    sum (toSemi K) F (sh (0 + q) 0) = F (idw 0 q)
  | 0, F, _ => by
    show K.add (F []) K.zero = F []
    lib_ring
  | q + 1, F, h => by
    show sum (toSemi K) F ((sh (0 + q) 0).map (List.cons false)) = F (false :: falses q)
    rw [sum_map]
    exact sum_sh_one0 q (fun w => F (false :: w))
      (fun w hw hne => h _ (Shuf.f hw) (fun e => hne (congrArg List.tail e)))

theorem sum_sh_one_step (p : Nat)
    (ih : ∀ (q : Nat) (F : List Bool → R), (∀ w, Shuf p q w → w ≠ idw p q → F w = K.zero) →
      sum (toSemi K) F (sh (p + q) p) = F (idw p q)) :
    ∀ (q : Nat) (F : List Bool → R), (∀ w, Shuf (p + 1) q w → w ≠ idw (p + 1) q → F w = K.zero) →
      sum (toSemi K) F (sh (p + 1 + q) (p + 1)) = F (idw (p + 1) q)
  | 0, F, h => by
    show sum (toSemi K) F ((sh p p).map (List.cons true) ++ (sh p (p + 0 + 1)).map (List.cons false))
      = F (true :: idw p 0)
    rw [sh_gt p 0, sum_append, sum_map]
    have e1 : sum (toSemi K) (fun a => F (true :: a)) (sh p p) = F (true :: idw p 0) :=
      ih 0 (fun w => F (true :: w)) (fun w hw hne => h _ (Shuf.t hw) (fun e => hne (congrArg List.tail e)))
    rw [e1]
    show K.add (F (true :: idw p 0)) K.zero = F (true :: idw p 0)
    lib_ring
  | q + 1, F, h => by
    show sum (toSemi K) F ((sh (p + 1 + q) p).map (List.cons true) ++ (sh (p + 1 + q) (p + 1)).map (List.cons false))
      = F (true :: idw p (q + 1))
    rw [sum_append, sum_map, sum_map]
    have e1 : sum (toSemi K) (fun a => F (true :: a)) (sh (p + 1 + q) p) = F (true :: idw p (q + 1)) := by
      rw [succ_add' p q]
      exact ih (q + 1) (fun w => F (true :: w)) (fun w hw hne => h _ (Shuf.t hw) (fun e => hne (congrArg List.tail e)))
    rw [e1]
    rw [sum_sh_zero K (p + 1) q (fun w => F (false :: w)) (fun w hw => h _ (Shuf.f hw) (fun e => nomatch e))]
    show K.add (F (true :: idw p (q + 1))) K.zero = F (true :: idw p (q + 1))
    lib_ring

/-- a sum over all (p, q)-shuffles of a function vanishing off the identity shuffle is its value there. -/
theorem sum_sh_one : ∀ (p q : Nat) (F : List Bool → R), (∀ w, Shuf p q w → w ≠ idw p q → F w = K.zero) →
    sum (toSemi K) F (sh (p + q) p) = F (idw p q)
  | 0 => sum_sh_one0 K
  | p + 1 => sum_sh_one_step K p (sum_sh_one p)

end LibShufPath

#print axioms LibShufPath.shuf_idw
#print axioms LibShufPath.shuf0
#print axioms LibShufPath.sh_gt
#print axioms LibShufPath.sum_sh_zero
#print axioms LibShufPath.sum_sh_one
