/-
  bsd/MonskyCheck.lean — T39 cycle 115: Monsky's 2-Selmer matrix computed in Lean.

  For squarefree n ≤ 200 (n = p₁…p_k or 2p₁…p_k), Monsky's 2k × 2k matrix over F₂ (Heath-Brown 1994,
  appendix) built from Legendre symbols (p_j | p_i), (2 | p_i), (−1 | p_i), (−2 | p_i). Its F₂-rank is computed
  by Gaussian elimination on bit-rows, all by rfl:
    sel_zero   rank = 2k (s₂(n) = 0) for the 38 n listed — by Monsky's theorem (cited) the 2-Selmer groups
               are trivial, so rank E_n(Q) = 0 and Ш(E_n)[2] = 0 for each.
  The values agree with monsky.py and with the computed analytic ranks (BSD_LOG cycle 112).
-/
namespace MonskyCheck

def powmod (a e p : Nat) : Nat → Nat
  | 0 => 1 % p
  | f + 1 => if e = 0 then 1 % p else
      let h := powmod a (e / 2) p f
      let h2 := (h * h) % p
      if e % 2 = 1 then (h2 * (a % p)) % p else h2

/-- 1 iff (a | p) = −1 (p odd prime, p ∤ a) -/
def nonres (a p : Nat) : Nat := if powmod a ((p - 1) / 2) p 64 = p - 1 then 1 else 0

def isPrime (p : Nat) : Bool := Nat.blt 1 p && (List.range p).all (fun d => d < 2 || !(Nat.beq (p % d) 0))
def oddPrimes (m : Nat) : List Nat := (List.range (m + 1)).filter (fun p => Nat.blt 2 p && Nat.beq (m % p) 0 && isPrime p)

/-- row of bits as a list of 0/1 -/
def xorRow : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => match bs with
    | [] => []
    | b :: bs' => ((a + b) % 2) :: xorRow as bs'

def bitAt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, i + 1 => bitAt as i

/-- split off the first row with bit c set: (pivot, the other rows) -/
def takePiv (c : Nat) : List (List Nat) → Option (List Nat) × List (List Nat)
  | [] => (none, [])
  | r :: rs => if Nat.beq (bitAt r c) 1 then (some r, rs) else
      let p := takePiv c rs
      (p.1, r :: p.2)

def rankF2 : Nat → List (List Nat) → Nat → Nat
  | 0, _, _ => 0
  | f + 1, rows, c =>
    match takePiv c rows with
    | (none, _) => if c < (rows.headD []).length then rankF2 f rows (c + 1) else 0
    | (some piv, rest) =>
      1 + rankF2 f (rest.map (fun r => if Nat.beq (bitAt r c) 1 then xorRow r piv else r)) (c + 1)

def rowAt : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => rowAt rs i

def natAt (l : List Nat) (i : Nat) (dflt : Nat) : Nat :=
  match l, i with
  | [], _ => dflt
  | a :: _, 0 => a
  | _ :: as, i + 1 => natAt as i dflt

def monsky (n : Nat) : List (List Nat) :=
  let even := Nat.beq (n % 2) 0
  let m := if even then n / 2 else n
  let ps := oddPrimes m
  let k := ps.length
  let idx := List.range k
  let A := idx.map (fun i => idx.map (fun j =>
    if i = j then (idx.foldl (fun s j' => if j' = i then s else s + nonres (natAt ps j' 1) (natAt ps i 1)) 0) % 2
    else nonres (natAt ps j 1) (natAt ps i 1)))
  let D := fun (u : Nat) => idx.map (fun i => idx.map (fun j => if i = j then nonres u (natAt ps i 1) else 0))
  let add := fun (X Y : List (List Nat)) => (X.zip Y).map (fun (r, s) => xorRow r s)
  let T := fun (X : List (List Nat)) => idx.map (fun j => idx.map (fun i => bitAt (rowAt X i) j))
  let D2 := D 2
  let Dm2 := D ((ps.foldl (fun s p => s * p) 1) * 4 - 2)
  let Dm1 := D ((ps.foldl (fun s p => s * p) 1) * 4 - 1)
  if even then
    ((D2.zip (add A D2)).map (fun (r, s) => r ++ s)) ++ (((add (T A) D2).zip Dm1).map (fun (r, s) => r ++ s))
  else
    (((add A D2).zip D2).map (fun (r, s) => r ++ s)) ++ ((D2.zip (add A Dm2)).map (fun (r, s) => r ++ s))

def s2 (n : Nat) : Nat :=
  let M := monsky n
  2 * (oddPrimes (if Nat.beq (n % 2) 0 then n / 2 else n)).length - rankF2 (2 * M.length + 2) M 0

def selZeroList : List Nat := [1, 2, 3, 10, 11, 19, 26, 33, 35, 42, 43, 51, 57, 58, 59, 66, 67, 74, 83, 91, 105, 106, 107, 114, 115, 122, 123, 129, 130, 131, 139, 163, 170, 177, 179, 186, 187, 195]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero : selZeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl

def selPos : List (Nat × Nat) := [(5, 1), (6, 1), (7, 1), (13, 1), (14, 1), (15, 1), (17, 2), (21, 1), (22, 1), (23, 1), (29, 1), (30, 1), (31, 1), (34, 2), (37, 1), (38, 1), (39, 1), (41, 2), (46, 1), (47, 1), (53, 1), (55, 1), (61, 1), (62, 1), (65, 2), (69, 1), (70, 1), (71, 1), (73, 2), (77, 1), (78, 1), (79, 1), (82, 2), (85, 1), (86, 1), (87, 1), (89, 2), (93, 1), (94, 1), (95, 1), (97, 2), (101, 1), (102, 1), (103, 1), (109, 1), (110, 1), (111, 1), (113, 2), (118, 1), (119, 1), (127, 1), (133, 1), (134, 1), (137, 2), (138, 2), (141, 1), (142, 1), (143, 1), (145, 2), (146, 2), (149, 1), (151, 1), (154, 2), (155, 2), (157, 1), (158, 1), (159, 1), (161, 2), (165, 1), (166, 1), (167, 1), (173, 1), (174, 1), (178, 2), (181, 1), (182, 1), (183, 1), (185, 2), (190, 1), (191, 1), (193, 2), (194, 2), (197, 1), (199, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos : selPos.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck

#print axioms MonskyCheck.sel_zero
#print axioms MonskyCheck.sel_pos
