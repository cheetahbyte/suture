#include <array>
#include <meta>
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
