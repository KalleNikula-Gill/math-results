#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#include <gmpxx.h>

using cpp_int = mpz_class;
using i64 = std::int64_t;
using i128 = __int128_t;
using Matrix = std::vector<std::vector<int>>;
using Vec = std::vector<int>;
constexpr int T = 662671875, P = 1000003, SP = 101;
const cpp_int scale = cpp_int(1) << 44;
const cpp_int threshold = cpp_int(T) * T * scale;

cpp_int power(cpp_int x, int n) {
    cpp_int ans = 1;
    while (n--) ans *= x;
    return ans;
}

std::vector<Vec> partitions(int n) {
    std::vector<Vec> out;
    Vec parts;
    std::function<void(int, int)> visit = [&](int left, int first) {
        if (!left) { out.push_back(parts); return; }
        for (int s = first; s <= left; ++s) {
            parts.push_back(s);
            visit(left - s, s);
            parts.pop_back();
        }
    };
    visit(n, 1);
    return out;
}

int mod(i64 x, int p) {
    int v = x % p;
    return v < 0 ? v+p : v;
}

int inverse(int x, int p) {
    int ans = 1;
    for (int e = p-2; e; e /= 2) {
        if (e % 2) ans = i64(ans)*x % p;
        x = i64(x)*x % p;
    }
    assert(x || ans);
    return ans;
}

Matrix inverse_mod(Matrix a) {
    int n = a.size();
    for (int i = 0; i < n; ++i) {
        for (int& x : a[i]) x = mod(x, P);
        a[i].resize(2*n);
        a[i][n+i] = 1;
    }
    for (int i = 0; i < n; ++i) {
        int j = i;
        while (j < n && !a[j][i]) ++j;
        assert(j < n);
        std::swap(a[i], a[j]);
        int v = inverse(a[i][i], P);
        for (int& x : a[i]) x = i64(x)*v % P;
        for (int row = 0; row < n; ++row) if (row != i && a[row][i]) {
            int t = a[row][i];
            for (int col = i; col < 2*n; ++col)
                a[row][col] = mod(a[row][col]-i64(t)*a[i][col], P);
        }
    }
    for (Vec& row : a) row.erase(row.begin(), row.begin()+n);
    return a;
}

class Span {
    std::vector<Vec> basis;
public:
    explicit Span(int n) : basis(n) {}
    bool adjoin(Vec v) {
        for (int& x : v) x = mod(x, SP);
        int n = v.size();
        for (int j = 0; j < n; ++j) if (int a = v[j]) {
            if (basis[j].empty()) {
                int f = inverse(a, SP);
                for (int& x : v) x = x*f % SP;
                basis[j] = std::move(v);
                return true;
            }
            const Vec& w = basis[j];
            for (int h = j; h < n; ++h) v[h] = mod(v[h]-a*w[h], SP);
        }
        return false;
    }
};

struct BlockData {
    i64 L = 1, R;
    cpp_int det;
    explicit BlockData(const Vec& blocks) {
        cpp_int prod = 1;
        int m = 0;
        for (int s : blocks) {
            m += s; L = std::lcm(L, i64(5+s)); prod *= 5+s;
        }
        R = 4*L;
        for (int s : blocks) R -= s*L/(5+s);
        det = power(4,m-1)*power(5,m-int(blocks.size()))*prod*R/L;
    }
};

cpp_int maximum_deletion() {
    cpp_int best = 0;
    for (const Vec& b : partitions(22)) best = std::max(best, BlockData(b).det);
    return best;
}

i128 as128(const cpp_int& x) {
    assert(x >= 0 && x < (cpp_int(1) << 126));
    unsigned __int128 result = 0;
    mpz_export(&result, nullptr, 1, sizeof(result), 0, 0, x.get_mpz_t());
    return i128(result);
}

i128 integer_root(i128 v) {
    assert(v > 0);
    i128 x = 1;
    while (x*x < v) x *= 2;
    while (true) {
        i128 y = (x + v/x)/2;
        if (y >= x) return x;
        x = y;
    }
}

