#include <array>
#include <expected>
#include <meta>
#include <string_view>
#include <utility>

enum class Phase : unsigned char { idle, active, stopped };
using enum Phase;

consteval auto states() {
    std::array<Phase, 3> result{};
    unsigned index = 0;
    for (auto e : std::meta::enumerators_of(^^Phase))
        result[index++] = std::meta::extract<Phase>(e);
    return result;
}

constexpr auto phases = states();

bool listed(const Phase p)
    post (r: r == (std::to_underlying(p) < 3))
{
    for (auto value : phases)
        if (p == value)
            return true;
    return false;
}

Phase classify(const Phase p)
    post (r: r == (p == idle ? active : stopped))
{
    switch (p) {
        case idle: return phases[1];
        case active:
        case stopped: return phases[2];
        default: return stopped;
    }
}

class Session {
    Phase phase_;
    int id_;

public:
    explicit Session(Phase p) : phase_(p), id_(42) {}
    Phase phase() const noexcept { return phase_; }
    bool allows(Phase next) const {
        return (phase_ == idle && next == active) || (phase_ == active && next == stopped);
    }
    void advance(const Phase next)
        pre (allows(next))
        post (phase() == next && id_ == 42)
    {
        phase_ = next;
        id_ = 42;
    }
};

void exercise() {
    Session session(idle);
    session.advance(active);
    session.advance(stopped);
    contract_assert(session.phase() == stopped);
}

using Result = std::expected<int, short>;
using Status = std::expected<void, short>;

Result nonzero(int n) {
    if (n == 0)
        return std::unexpected(short(-1));
    return n;
}

void outcomes(int n, short error) {
    Result value(n);
    Result failure = std::unexpected(error);
    contract_assert(value == n && failure != value);
    contract_assert(failure == std::unexpected(error));
    contract_assert(failure.error() == error);
    contract_assert(value.value() == *value);
    contract_assert(nonzero(0) == std::unexpected(-1));
    contract_assert(nonzero(3) == 3);
    Result stored = std::unexpected(short(2));
    contract_assert(stored.error() == 2);
    stored = 7;
    contract_assert(stored == Result(7));
    stored = std::unexpected(short(3));
    contract_assert(stored != std::unexpected(2));
    Status ok{};
    Status bad = std::unexpected(short(2));
    contract_assert(ok.has_value() && !bad && bad != ok);
    contract_assert(bad == std::unexpected(short(2)));
}

void compare(const Result& a, Result b) pre (a == b) {
    if (a)
        contract_assert(*a == *b);
    else
        contract_assert(a.error() == b.error());
}

void views(std::string_view a, std::string_view b) {
    contract_assert(a.size() == a.length());
    contract_assert(a.empty() == (a.length() == 0));
    if (a == b)
        contract_assert(a.size() == b.size());
    std::string_view empty;
    std::string_view bytes{"a\0b", 3};
    std::string_view prefix("abcdef", 3);
    contract_assert(empty.empty());
    contract_assert(bytes.size() == 3 && bytes != "a");
    contract_assert(prefix == "abc" && prefix != "xyz");
}

std::string_view greeting() post (result: result == "hello") {
    return "hello";
}
