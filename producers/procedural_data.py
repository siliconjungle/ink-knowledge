"""Ordinary Ink constructor proposals; complete source checks admit images."""
import json


def constructor(recipe, maximum, library):
    if (not isinstance(recipe, list) or not 2 <= len(recipe) <= 65536
            or any(type(n) is not int or not 0 <= n < 1 << 32 for n in recipe)
            or type(maximum) is not int or not 0 <= maximum <= 1_048_576):
        raise ValueError('bounded procedural constructor proposal')
    source = ('module ink_data_image;import ' + json.dumps(str(library)) + ' as data;\n'
              'fn make()->List<u32>{return data.decode('
              + json.dumps(recipe, separators=(',', ':')) + ',' + str(maximum)
              + ').fold(fn(value)=>value,fn(error)=>[]);}\n')
    if len(source.encode()) > 1_000_000:
        raise ValueError('procedural constructor source budget')
    return source
