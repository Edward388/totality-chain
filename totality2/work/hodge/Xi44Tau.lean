/-
  hodge/Xi44Tau.lean — T41 (G479c-t): a parity invariant for the exceptional character ξ_44 = (8, 11, 15, 19, 27, 31, 43)_44.
  τ(a) = parity of the number of entries equal to 11 or 33 (the elements of order 4 in Z/44). τ is additive under
  concatenation, vanishes on every pair (x, 44 − x) and on every Hasse–Davenport tuple of degree 44, and τ(ξ_44) = 1.
  So ξ_44 is not congruent, modulo the integer span of pairs and Hasse–Davenport tuples, to any tuple with τ = 0
  (with the measured fact that every balanced tuple of length ≤ 6 has τ = 0, this is the length bound ℓ(ξ_44) ≥ 7
  for this lattice; the enumeration is a separate file).
    par, par_append, hdT, pairs, hds, tau_pairs, tau_hd, tau_xi, gens_len

  Lean 4 core, rfl.
-/
namespace Xi44Tau

/-- parity of the number of entries equal to 11 or 33 -/
def par : List Nat → Bool
  | [] => false
  | x :: t => Bool.xor (Nat.beq x 11 || Nat.beq x 33) (par t)

/-- τ is additive under concatenation -/
theorem par_append : ∀ l1 l2 : List Nat, par (l1 ++ l2) = Bool.xor (par l1) (par l2)
  | [], l2 => by
    show par l2 = Bool.xor false (par l2)
    generalize par l2 = q
    cases q <;> rfl
  | x :: t, l2 => by
    show Bool.xor (Nat.beq x 11 || Nat.beq x 33) (par (t ++ l2))
      = Bool.xor (Bool.xor (Nat.beq x 11 || Nat.beq x 33) (par t)) (par l2)
    rw [par_append t l2]
    generalize (Nat.beq x 11 || Nat.beq x 33) = c
    generalize par t = p
    generalize par l2 = q
    cases c <;> cases p <;> cases q <;> rfl

def nz : List Nat → List Nat
  | [] => []
  | x :: t => if Nat.beq x 0 then nz t else x :: nz t

/-- the Hasse–Davenport tuple (a + kq)_k, −da, (−kq)_{k ≥ 1} modulo m, q = m / d, zeros removed -/
def hdT (m d a : Nat) : List Nat :=
  nz ((List.range d).map (fun k => (a + k * (m / d)) % m) ++ [(m - (d * a) % m) % m]
    ++ ((List.range d).drop 1).map (fun k => (m - (k * (m / d)) % m) % m))

def pairs (m : Nat) : List (List Nat) := ((List.range m).drop 1).map (fun x => [x, m - x])

def divs (m : Nat) : List Nat := (List.range (m + 1)).filter (fun d => Nat.ble 2 d && Nat.beq (m % d) 0)

def hds (m : Nat) : List (List Nat) := cat' ((divs m).map (fun d => ((List.range m).drop 1).map (fun a => hdT m d a)))
where cat' : List (List (List Nat)) → List (List Nat)
  | [] => []
  | l :: t => l ++ cat' t

def allF : List (List Nat) → Bool
  | [] => true
  | l :: t => !(par l) && allF t

theorem tau_pairs : allF (pairs 44) = true := rfl
set_option maxRecDepth 100000 in
theorem tau_hd : allF (hds 44) = true := rfl
theorem tau_xi : par [8, 11, 15, 19, 27, 31, 43] = true := rfl
set_option maxRecDepth 100000 in
theorem gens_len : (pairs 44).length + (hds 44).length = 258 := rfl

end Xi44Tau

#print axioms Xi44Tau.par_append
#print axioms Xi44Tau.tau_pairs
#print axioms Xi44Tau.tau_hd
#print axioms Xi44Tau.tau_xi
#print axioms Xi44Tau.gens_len
