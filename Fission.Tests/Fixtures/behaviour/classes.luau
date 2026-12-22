--@ class_reads_constant
local scale = 3
local label = "k"
class Shape
    public size
    function area(self)
        return self.size * scale, label
    end
    function grow(self, by)
        self.size += by or scale
        return self
    end
end
local s = Shape { size = 4 }
print(s:area())
print(s:grow():area())
print(s:grow(1):area())
--@ nested_receiver
class Outer
    public tag
    function make(self)
        local class Inner
            public own
            function both(self)
                return self.own
            end
            function outer(me)
                return me.own .. self.tag
            end
        end
        return Inner { own = "in" }
    end
end
local made = Outer { tag = "out" }:make()
print(made:both(), made:outer())
