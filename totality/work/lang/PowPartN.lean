/-
  lang/PowPartN — LGL Shimura step, piece E2 (partitions of unity by powers, for a finite cover). For a list of pairs
  (a_i, f_i) (the D(f_i) of lang/ZarSepN) and n, there are coefficients C_i with
      (Σ a_i f_i)^e = Σ C_i f_i^n                       (pow_wsum; e = lang/ZarSepN.ex, by lang/CechH1Two.pow_split)
  so Σ a_i f_i = 1 gives Σ C_i f_i^n = 1 (pow_partN): the powers f_i^n again cover Spec R. This is the input of the
  gluing of compatible sections x_i / f_i^n on a finite cover (next: ZarGlueN).
    wsum, wsum_scale, pow_wsum, pow_partN
  Lean 4 core plus lang/CechH1Two; proofs by hand (lib_ring), no axioms.
-/
import lang.CechH1Two

namespace PowPartN

open DetChain LibRing FrobTrace2 ZarSepN CechH1Two

section
variable {R : Type} (K : CRing R)

/-- Σ C_i f_i^n along two lists. -/
def wsum (n : Nat) : List R → List (R × R) → R
  | C :: Cs, p :: ps => K.add (K.mul C (powR K p.2 n)) (wsum n Cs ps)
  | [], _ => K.zero
  | _ :: _, [] => K.zero

theorem wsum_scale (n : Nat) (B : R) : ∀ (Cs : List R) (ps : List (R × R)),
    K.mul B (wsum K n Cs ps) = wsum K n (Cs.map (fun C => K.mul B C)) ps
  | C :: Cs, p :: ps => by
    show K.mul B (K.add (K.mul C (powR K p.2 n)) (wsum K n Cs ps))
      = K.add (K.mul (K.mul B C) (powR K p.2 n)) (wsum K n (Cs.map (fun C => K.mul B C)) ps)
    rw [← wsum_scale n B Cs ps]
    lib_ring
  | [], _ => by
    show K.mul B K.zero = K.zero
    lib_ring
  | _ :: _, [] => by
    show K.mul B K.zero = K.zero
    lib_ring

/-- **(Σ a_i f_i)^e = Σ C_i f_i^n for some coefficients C_i.** -/
theorem pow_wsum (n : Nat) : ∀ cs : List (R × R), Exists fun Cs : List R =>
    powR K (lc K cs) (ex n cs) = wsum K n Cs cs
  | [] => ⟨[], by
      show K.mul K.zero K.one = K.zero
      lib_ring⟩
  | p :: ps => by
    obtain ⟨Cs, hCs⟩ := pow_wsum n ps
    obtain ⟨A, B, h⟩ := pow_split K (K.mul p.1 p.2) (lc K ps) n (ex n ps)
    refine ⟨K.mul A (powR K p.1 n) :: Cs.map (fun C => K.mul B C), ?_⟩
    show powR K (K.add (K.mul p.1 p.2) (lc K ps)) (n + ex n ps)
      = K.add (K.mul (K.mul A (powR K p.1 n)) (powR K p.2 n)) (wsum K n (Cs.map (fun C => K.mul B C)) ps)
    rw [h, ← wsum_scale K n B Cs ps, ← hCs, powR_mul K p.1 p.2 n]
    lib_ring

/-- **Σ a_i f_i = 1 gives Σ C_i f_i^n = 1.** -/
theorem pow_partN (n : Nat) (cs : List (R × R)) (h1 : lc K cs = K.one) :
    Exists fun Cs : List R => wsum K n Cs cs = K.one := by
  obtain ⟨Cs, h⟩ := pow_wsum K n cs
  refine ⟨Cs, ?_⟩
  rw [← h, h1]
  exact powR_one K (ex n cs)

end

end PowPartN

#print axioms PowPartN.wsum
#print axioms PowPartN.wsum_scale
#print axioms PowPartN.pow_wsum
#print axioms PowPartN.pow_partN
