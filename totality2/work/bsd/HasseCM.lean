/-
  bsd/HasseCM.lean — T39 cycle 101: the Hasse bound for the two CM families at every small prime, split
  primes included: for every prime 5 ≤ p ≤ 97 and every D ∈ [1, p),
      y² = x³ + Dx  and  y² = x³ + D  have  (p − N)² ≤ 4p,   N = #{(x, y) ∈ F_p²}
  (a_p = p − N; #E(F_p) = N + 1). Checked by rfl (Kamiak). At the inert primes this is a_p = 0 (proved for
  all p in SupersingularCount, CubeCount); at the split primes it is the Hasse bound (cited for all p).
-/
namespace HasseCM

def cnt (p : Nat) (f : Nat → Nat) : Nat :=
  (List.range p).foldl (fun s x => (List.range p).foldl (fun s y =>
    if (y * y) % p = (f x) % p then s + 1 else s) s) 0

def sq (n : Nat) : Nat := n * n
def hasseOK (p N : Nat) : Bool := Nat.ble (sq (p - N)) (4 * p) && Nat.ble (sq (N - p)) (4 * p)

def famOK (p : Nat) : Bool :=
  (List.range p).all (fun D => Nat.beq D 0 ||
    (hasseOK p (cnt p (fun x => x * x * x + D * x)) && hasseOK p (cnt p (fun x => x * x * x + D))))

def primes : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_5 : famOK 5 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_7 : famOK 7 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_11 : famOK 11 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_13 : famOK 13 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_17 : famOK 17 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_19 : famOK 19 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_23 : famOK 23 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_29 : famOK 29 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_31 : famOK 31 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_37 : famOK 37 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_41 : famOK 41 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_43 : famOK 43 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_47 : famOK 47 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_53 : famOK 53 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_59 : famOK 59 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_61 : famOK 61 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_67 : famOK 67 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_71 : famOK 71 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_73 : famOK 73 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_79 : famOK 79 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_83 : famOK 83 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_89 : famOK 89 = true := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasse_97 : famOK 97 = true := rfl

end HasseCM

#print axioms HasseCM.hasse_5
#print axioms HasseCM.hasse_7
#print axioms HasseCM.hasse_11
#print axioms HasseCM.hasse_13
#print axioms HasseCM.hasse_17
#print axioms HasseCM.hasse_19
#print axioms HasseCM.hasse_23
#print axioms HasseCM.hasse_29
#print axioms HasseCM.hasse_31
#print axioms HasseCM.hasse_37
#print axioms HasseCM.hasse_41
#print axioms HasseCM.hasse_43
#print axioms HasseCM.hasse_47
#print axioms HasseCM.hasse_53
#print axioms HasseCM.hasse_59
#print axioms HasseCM.hasse_61
#print axioms HasseCM.hasse_67
#print axioms HasseCM.hasse_71
#print axioms HasseCM.hasse_73
#print axioms HasseCM.hasse_79
#print axioms HasseCM.hasse_83
#print axioms HasseCM.hasse_89
#print axioms HasseCM.hasse_97
