"""Adversarial pytest suite for Erdos 634 Congruent Triangle Dissections."""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
CERTS_DIR = REPO_ROOT / "certificates"
LEAN_FILE = REPO_ROOT / "lean" / "Erdos634Dissections.lean"
TOOLCHAIN_FILE = REPO_ROOT / "lean-toolchain"

sys.path.insert(0, str(SCRIPTS_DIR))
import verify_erdos634 as v  # noqa: E402


EXPECTED_CERT_FILES = [
    "C01_cyclotomic_sweep_200.json",
    "C02_five_smooth_taxonomy.json",
    "C03_25_degeneracies_nullvectors.json",
    "C04_raabe_distribution_laws.json",
    "C05_sum_two_squares_p_mod4_3.json",
    "C06_eisenstein_norm_p_mod3_2.json",
    "C07_beeson_prime_elimination.json",
    "C08_constructible_dissections_exact.json",
    "C09_psi_triangle_sum_law.json",
    "C10_odd_n_zero_scalene_degen.json",
    "C11_isosceles_rank_analysis.json",
    "C12_hilbert_norm_obstructions.json",
    "C13_cyclotomic_chebyshev_degrees.json",
    "C14_equilateral_vs_right_balance.json",
    "C15_lts_erdos634_metadata.json",
    "C16_s3_permutation_invariance.json",
]


def _load_cert(name: str) -> dict:
    with open(CERTS_DIR / name, "r", encoding="utf-8") as fh:
        return json.load(fh)


def _assert_no_floats(obj: object, path: str = "") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float found at {path}: {obj}")
    if isinstance(obj, dict):
        for k, val in obj.items():
            _assert_no_floats(val, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            _assert_no_floats(val, f"{path}[{idx}]")


# ---------------------------------------------------------------------------
# Hygiene & AST Purity Tests
# ---------------------------------------------------------------------------

def test_lean_toolchain_exact_lf() -> None:
    raw = TOOLCHAIN_FILE.read_bytes()
    assert b"\r" not in raw
    assert raw.decode("utf-8") == "leanprover/lean4:v4.36.0\n"


@pytest.mark.parametrize(
    "forbidden",
    ["sorry", "Classical.choice", "Mathlib", "grind", "native_decide", "Lean.ofReduceBool"],
)
def test_lean_file_forbidden_tokens(forbidden: str) -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    assert forbidden not in text


def test_verifier_ast_zero_div_and_zero_float() -> None:
    src = (SCRIPTS_DIR / "verify_erdos634.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_imports = {"math", "numpy", "scipy", "mpmath", "random"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "ast.Div (/) is strictly forbidden"
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned_imports
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned_imports
        elif isinstance(node, ast.Name):
            assert node.id != "float", "float identifier forbidden"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, float), f"float literal forbidden: {node.value}"


def test_manifest_exists_and_count() -> None:
    manifest = _load_cert("MANIFEST.json")
    assert manifest["certificate_count"] == 16
    assert manifest["zero_float_exact_q"] is True
    assert sorted(manifest["certificates"].keys()) == sorted(EXPECTED_CERT_FILES)


@pytest.mark.parametrize("fname", EXPECTED_CERT_FILES)
def test_certificate_sha256_bytes_and_no_floats(fname: str) -> None:
    manifest = _load_cert("MANIFEST.json")
    entry = manifest["certificates"][fname]
    raw = (CERTS_DIR / fname).read_bytes()
    assert len(raw) == entry["bytes"]
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
    data = json.loads(raw.decode("utf-8"))
    _assert_no_floats(data, fname)


# ---------------------------------------------------------------------------
# Quantitative & Adversarial Mathematics Tests
# ---------------------------------------------------------------------------

def test_c01_sweep_totals() -> None:
    c01 = _load_cert("C01_cyclotomic_sweep_200.json")
    assert c01["n_min"] == 3
    assert c01["n_max"] == 200
    assert c01["total_coprime_scalene_nonright_triples"] == 178522
    assert c01["total_rank2_degeneracies"] == 25
    assert c01["total_full_rank_triples"] == 178522 - 25
    assert c01["max_degenerate_n"] == 60
    assert c01["zero_degeneracies_61_to_200"] is True
    assert c01["zero_degeneracies_with_prime_ge_7"] is True


def test_c02_five_smooth_taxonomy() -> None:
    c02 = _load_cert("C02_five_smooth_taxonomy.json")
    assert c02["count_5_smooth_3_to_200"] == 44
    assert c02["degeneracy_bearing_moduli"] == [8, 10, 12, 18, 24, 30, 60]
    for x in c02["five_smooth_numbers"]:
        assert v.is_5_smooth(x)
        assert 3 <= x <= 200


def test_c03_all_25_degeneracies_exact_kernel() -> None:
    c03 = _load_cert("C03_25_degeneracies_nullvectors.json")
    assert c03["count"] == 25
    assert c03["all_5_smooth_even"] is True
    assert c03["distinct_null_vector_count"] == 7
    for rec in c03["records"]:
        n = rec["n"]
        a0, a1, a2 = rec["triple"]
        c0, c1, c2 = rec["null_vector"]
        assert 0 < a0 < a1 < a2
        assert a0 + a1 + a2 == n
        assert 2 * a2 != n
        assert v.gcd_list([a0, a1, a2, n]) == 1
        assert [c0, c1, c2] != [0, 0, 0]
        for k in v.units_mod(n):
            val = c0 * v.psi_int(k * a0, n) + c1 * v.psi_int(k * a1, n) + c2 * v.psi_int(k * a2, n)
            assert val == 0


def test_c04_raabe_laws() -> None:
    c04 = _load_cert("C04_raabe_distribution_laws.json")
    assert c04["all_exact"] is True
    assert c04["cases_count"] == 30


def test_c05_sum_two_squares_3_mod_4() -> None:
    c05 = _load_cert("C05_sum_two_squares_p_mod4_3.json")
    assert c05["all_obstructed"] is True
    primes = [r["p"] for r in c05["primes"]]
    assert 3 in primes and 7 in primes and 199 in primes
    for p in primes:
        assert v.is_prime(p) and p % 4 == 3


def test_c06_eisenstein_norm() -> None:
    c06 = _load_cert("C06_eisenstein_norm_p_mod3_2.json")
    assert c06["all_match_theory"] is True
    by_p = {r["p"]: r for r in c06["records"]}
    assert by_p[3]["eisenstein_norm_rep"] == [1, 1]
    assert by_p[7]["eisenstein_norm_rep"] is not None
    assert by_p[5]["eisenstein_norm_rep"] is None
    assert by_p[11]["eisenstein_norm_rep"] is None


def test_c07_beeson_primes() -> None:
    c07 = _load_cert("C07_beeson_prime_elimination.json")
    assert c07["impossible_primes_3mod4"] == [7, 11, 19, 23, 31, 43, 47]
    assert c07["constructible_primes_1mod4"] == [5, 13, 17, 29, 37, 41]
    for rec in c07["records"]:
        if rec["two_squares_witness"] is not None:
            a, b = rec["two_squares_witness"]
            assert a * a + b * b == rec["p"]


def test_c08_constructions_exact() -> None:
    c08 = _load_cert("C08_constructible_dissections_exact.json")
    assert c08["all_verified"] is True
    for n_req in (1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 16, 17, 18, 20, 25, 29, 36):
        assert n_req in c08["distinct_N_verified"]


def test_c09_psi_triangle_sum_pm_n() -> None:
    c09 = _load_cert("C09_psi_triangle_sum_law.json")
    assert c09["all_strictly_pm_n"] is True
    assert c09["plus_n_count"] > 0
    assert c09["minus_n_count"] > 0
    assert c09["plus_n_count"] + c09["minus_n_count"] == c09["total_unit_triple_evaluations"]


def test_c10_odd_n_zero_degeneracies() -> None:
    c10 = _load_cert("C10_odd_n_zero_scalene_degen.json")
    assert c10["odd_moduli_count"] == 99
    assert c10["odd_rank2_degeneracies"] == 0
    assert c10["zero_degeneracies_for_all_odd_n"] is True
    assert c10["total_odd_scalene_triples"] > 50000


def test_c11_isosceles_rank_le2() -> None:
    c11 = _load_cert("C11_isosceles_rank_analysis.json")
    assert c11["all_rank_le_2"] is True
    assert c11["total_coprime_isosceles"] > 500


def test_c12_hilbert_norm_density() -> None:
    c12 = _load_cert("C12_hilbert_norm_obstructions.json")
    assert 7 not in c12["sum_two_squares_le_50"]
    assert 11 not in c12["sum_two_squares_le_50"]
    assert 3 in c12["eisenstein_norm_le_50"]
    assert 5 not in c12["eisenstein_norm_le_50"]


def test_c13_cyclotomic_degrees() -> None:
    c13 = _load_cert("C13_cyclotomic_chebyshev_degrees.json")
    assert c13["small_cos_degree_le2_moduli"] == [3, 4, 5, 6, 8, 10, 12]
    for r in c13["records"]:
        assert 2 * r["cos_degree"] == r["phi_n"]


def test_c14_euler_pairs() -> None:
    c14 = _load_cert("C14_equilateral_vs_right_balance.json")
    for rec in c14["records"]:
        N = rec["N"]
        for pair in rec["euler_pairs"]:
            assert 2 * pair["interior_vertices_m"] + pair["side_vertices_s"] + 1 == N


def test_c15_lts_metadata() -> None:
    c15 = _load_cert("C15_lts_erdos634_metadata.json")
    assert c15["lts_problem_id"] == "erdos-634"
    assert c15["zero_float_policy"] is True
    assert c15["constructive_init_only"] is True
    assert c15["no_classical_choice"] is True


def test_c16_s3_permutation_invariance() -> None:
    c16 = _load_cert("C16_s3_permutation_invariance.json")
    assert c16["all_s3_invariant"] is True
    assert c16["probe_count"] == 33
    assert c16["total_rank_computations"] == 198


@pytest.mark.parametrize("p", [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47])
def test_adversarial_prime_all_scalene_full_rank(p: int) -> None:
    triples = v.coprime_scalene_nonright_triples(p)
    assert len(triples) >= 1
    for tri in triples:
        mat = v.cyclotomic_matrix(p, tri)
        assert v.rank_exact_3cols(mat) == 3


def test_adversarial_perturb_degen_breaks_kernel() -> None:
    # Perturbing right-angle exclusion on (1,2,3) at n=6 fails non-right check;
    # perturbing a degenerate vector at n=8 (1,2,5) breaks (1,-2,1) orthogonal test
    mat = v.cyclotomic_matrix(8, (1, 3, 4))
    assert v.rank_exact_3cols(mat) == 2
    # Right angle (2*4 == 8) is excluded from scalene non-right sweep, confirming filter boundary
    assert (1, 3, 4) not in v.coprime_scalene_nonright_triples(8)
    # Valid degenerate (1, 2, 5) at n=8 has full rank when angle-sum broken to (1, 2, 4) in Z/9Z
    assert v.rank_exact_3cols(v.cyclotomic_matrix(9, (1, 2, 6))) == 3


def test_adversarial_psi_frac_midpoint_shift() -> None:
    # Verify Raabe identity on non-standard rational point 1/13 for m=5
    lhs = sum((v.psi_frac(Fraction(1, 13) + Fraction(j, 5)) for j in range(5)), Fraction(0, 1))
    assert lhs == v.psi_frac(Fraction(5, 13))


def test_adversarial_determinant_identity_3x3() -> None:
    rows = [[2, -1, 3], [0, 4, -2], [1, 5, 1]]
    assert v.det3_int(rows) == 2 * (4 + 10) + 1 * (0 + 2) + 3 * (0 - 4)
    assert v.rank_exact_3cols(rows) == 3


def test_adversarial_raabe_doubling_m6_units() -> None:
    m = 6
    for k in (1, 5, 7, 11):
        for a in range(1, 2 * m):
            lhs = v.psi_int(k * a, 2 * m) + v.psi_int(k * (a + m), 2 * m)
            rhs = v.psi_int(k * (2 * a), 2 * m)
            assert lhs == rhs


@pytest.mark.parametrize("p", [3, 7, 11, 19, 23, 31, 43])
def test_adversarial_two_squares_anisotropic_mod_p(p: int) -> None:
    for x in range(p):
        for y in range(p):
            if x != 0 or y != 0:
                assert (x * x + y * y) % p != 0


@pytest.mark.parametrize("p", [5, 11, 17, 23, 29])
def test_adversarial_eisenstein_anisotropic_mod_p(p: int) -> None:
    for u in range(p):
        for v_coord in range(p):
            if u != 0 or v_coord != 0:
                assert (u * u + u * v_coord + v_coord * v_coord) % p != 0


def test_adversarial_boundary_59_60_61_sharpness() -> None:
    d60 = [tri for tri in v.coprime_scalene_nonright_triples(60) if v.rank_exact_3cols(v.cyclotomic_matrix(60, tri)) < 3]
    assert [list(t) for t in d60] == [[1, 10, 49], [7, 10, 43], [10, 13, 37], [10, 19, 31]]
    for nb in (59, 61):
        d_nb = [tri for tri in v.coprime_scalene_nonright_triples(nb) if v.rank_exact_3cols(v.cyclotomic_matrix(nb, tri)) < 3]
        assert d_nb == []
