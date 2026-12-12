/-
  lang/SigBox — T51 / G4 (b1) at all n, (sw1b′) assembled: **σ(n) as a sum over the primary elements of ℤ[θ]**:
  for n ≥ 1 with 11 ∤ n,
    σ(n) = Σ_{z ∈ box11 n} V(n, z),   V(n, z) = Σ_{(x₁, x₂) ∈ dp n} [x₁x₂ = n] [N z = x₁, z primary] C(x₂),
  where V(n, z) = C(n / d) when z is primary of norm d | n (lang/InnerBox.inner_pd) and 0 when z is not primary of
  any norm (lang/InnerBox.inner_none).  From lang/SigRC.sig_rc and lang/ConvBox.conv_box.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.InnerBox

namespace SigBox

open FTAChain DetChain YMChain FiniteRecChain HeckeMult11 ZMod

local notation "Z" => LibInt.intR

def V (n : Nat) (z : Int × Int) : Int :=
  sumK Z (fun x => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 z) (SigRC.Cn x.2))) (ConvMult.dp n)

theorem sig_box (n : Nat) (hn : 1 ≤ n) (h11 : ¬ md 10 n = 0) :
    SigmaMult.sig n = sumK Z (V n) (box11 n) :=
  (SigRC.sig_rc n hn h11).trans (ConvBox.conv_box n hn h11)

theorem v_pd (n d e : Nat) (hde : d * e = n) (hd : 1 ≤ d) (he : 1 ≤ e) (z : Int × Int) (hz : PD11 d z) :
    V n z = SigRC.Cn e :=
  InnerBox.inner_pd n d e hde hd he z hz

theorem v_none (n : Nat) (z : Int × Int) (hz : ∀ d, ¬ PD11 d z) : V n z = (Z).zero :=
  InnerBox.inner_none n z hz

end SigBox

#print axioms SigBox.V
#print axioms SigBox.sig_box
#print axioms SigBox.v_pd
#print axioms SigBox.v_none
