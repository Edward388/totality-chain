/-
  lib/LLBig.lean — T46 shared library, cycle 679 (G520): large Lucas–Lehmer examples.

    m61, m89, m107, m127   2⁶¹ − 1, 2⁸⁹ − 1, 2¹⁰⁷ − 1, 2¹²⁷ − 1 are prime (LLExample.ll_test, kernel GMP computation)
  Lean 4 core only, no axioms.
-/
import lib.LLExample

set_option maxRecDepth 200000

namespace LibLLBig
open LibLLExample

theorem m61 : ∀ d, d ∣ 2305843009213693951 → d = 1 ∨ d = 2305843009213693951 :=
  ll_test 59 2305843009213693950 rfl rfl
theorem m89 : ∀ d, d ∣ 618970019642690137449562111 → d = 1 ∨ d = 618970019642690137449562111 :=
  ll_test 87 618970019642690137449562110 rfl rfl
theorem m107 : ∀ d, d ∣ 162259276829213363391578010288127 → d = 1 ∨ d = 162259276829213363391578010288127 :=
  ll_test 105 162259276829213363391578010288126 rfl rfl
theorem m127 : ∀ d, d ∣ 170141183460469231731687303715884105727 → d = 1 ∨ d = 170141183460469231731687303715884105727 :=
  ll_test 125 170141183460469231731687303715884105726 rfl rfl

end LibLLBig

#print axioms LibLLBig.m61
#print axioms LibLLBig.m127

#print axioms LibLLBig.m89
#print axioms LibLLBig.m107
